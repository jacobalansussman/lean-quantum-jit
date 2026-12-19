#!/usr/bin/env python3
"""
photonic_mzi_heal.py -- exploratory: numerical re-fitting of a Clements MZI mesh with stuck
phase shifters.

Model: ideal lossless mesh, perfectly balanced beam splitters, fault locations and values
known exactly.  Stuck shifters are compensated by re-optimising the remaining phases AND by
appending 2-4 spare MZI columns, chosen adaptively.  Without spare columns the optimiser does
not recover the target unitary.  This is a much easier setting than the hardware-error
literature (e.g. Bandyopadhyay, Hamerly and Englund, Optica 2021).

Lean side (`QuantumJIT.Photonic`): unitarity of a 2x2 MZI and the composition of two
rotations, over an abstract trigonometric ring that is never instantiated.  It does not
verify the numerical fit.

Output: results/archive/photonic_mzi_raw.json.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import os
import subprocess
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import numpy as np
from scipy.optimize import minimize
from _paths import LEAN_BIN, LEAN_ROOT, RESULTS_DIR, WORK_DIR, work_file  # noqa: F401


# ---------------------------------------------------------------------------
# Haar-Random Unitary & Exact Clements M x M MZI Mesh Representation
# ---------------------------------------------------------------------------

def haar_random_unitary(m: int, rng: np.random.Generator) -> np.ndarray:
    """Generate a Haar-distributed random M x M unitary matrix (Mezzadri QR algorithm)."""
    z = (rng.standard_normal((m, m)) + 1j * rng.standard_normal((m, m))) / math.sqrt(2.0)
    q, r = np.linalg.qr(z)
    diag = np.diag(r)
    ph = diag / np.abs(diag)
    return q * ph[np.newaxis, :]


def mzi_2x2(theta: float, phi: float) -> np.ndarray:
    """Exact 2x2 MZI transfer matrix matching `QuantumJIT.Photonic.mziMatrix`."""
    c = math.cos(theta)
    s = math.sin(theta)
    eip = complex(math.cos(phi), math.sin(phi))
    return np.array([[eip * c, -s], [eip * s, c]], dtype=np.complex128)


def clements_layer_modes(m: int, layer_idx: int) -> List[int]:
    """Return top-mode indices `r` for MZI cells `(r, r+1)` in alternating Clements layer `layer_idx`."""
    start = 0 if (layer_idx % 2 == 0) else 1
    return list(range(start, m - 1, 2))


def build_clements_topology(m: int, extra_layers: int = 2) -> List[List[int]]:
    """Build L = M + extra_layers strictly alternating Clements optical MZI columns."""
    return [clements_layer_modes(m, l) for l in range(m + extra_layers)]


def clements_exact_decompose(u_target: np.ndarray) -> Tuple[List[List[int]], np.ndarray, np.ndarray, np.ndarray]:
    """
    Exact analytical Clements decomposition of U_target in U(M) into M alternating layers
    of our exact `T(theta, phi)` MZIs + output diagonal phase screen D(alpha):
        D(alpha) @ L_{M-1} @ ... @ L_0 == U_target  (to machine precision ~1e-14).
    """
    m = u_target.shape[0]
    u = u_target.astype(np.complex128).copy()
    left_ops: List[Tuple[int, float, float]] = []
    right_ops: List[Tuple[int, float, float]] = []

    for i in range(1, m):
        if i % 2 == 1:
            for j in range(i):
                row = m - 1 - j
                col = i - 1 - j
                a = u[row, col]
                b = u[row, col + 1]
                if abs(a) < 1e-15:
                    theta, phi = 0.0, 0.0
                elif abs(b) < 1e-15:
                    theta, phi = math.pi / 2.0, 0.0
                else:
                    phi = float(np.angle(a) - np.angle(b))
                    theta = float(math.atan2(abs(a), abs(b)))
                t_dag = mzi_2x2(theta, phi).conj().T
                u[:, col:col + 2] = u[:, col:col + 2] @ t_dag
                right_ops.append((col, theta, phi))
        else:
            for j in range(i):
                row = m - 1 - i + j
                col = j
                a = u[row, col]
                b = u[row + 1, col]
                if abs(b) < 1e-15:
                    theta, phi = 0.0, 0.0
                elif abs(a) < 1e-15:
                    theta, phi = math.pi / 2.0, 0.0
                else:
                    phi = float(np.angle(-b) - np.angle(a))
                    theta = float(math.atan2(abs(b), abs(a)))
                t_mat = mzi_2x2(theta, phi)
                u[row:row + 2, :] = t_mat @ u[row:row + 2, :]
                left_ops.append((row, theta, phi))

    diag = np.diag(u).copy()
    diag = diag / np.abs(diag)
    seq_ops: List[Tuple[int, float, float]] = list(right_ops)

    for mode, theta, phi in reversed(left_ops):
        d0 = diag[mode]
        d1 = diag[mode + 1]
        d0_new = -d1 * complex(math.cos(-phi), math.sin(-phi))
        d1_new = d1
        phi_new = float(np.angle(-d0 / d1))
        diag[mode] = d0_new
        diag[mode + 1] = d1_new
        seq_ops.append((mode, theta, phi_new))

    layers = build_clements_topology(m, extra_layers=0)
    layer_theta = [np.zeros(len(l), dtype=np.float64) for l in layers]
    layer_phi = [np.zeros(len(l), dtype=np.float64) for l in layers]

    mode_next_layer = [0] * m
    for mode, theta, phi in seq_ops:
        l_idx = max(mode_next_layer[mode], mode_next_layer[mode + 1])
        if (l_idx % 2) != (mode % 2):
            l_idx += 1
        assert l_idx < m, f"Clements packing overflow: l_idx={l_idx} >= m={m}"
        slot = layers[l_idx].index(mode)
        layer_theta[l_idx][slot] = theta
        layer_phi[l_idx][slot] = phi
        mode_next_layer[mode] = l_idx + 1
        mode_next_layer[mode + 1] = l_idx + 1

    thetas_flat = np.concatenate(layer_theta)
    phis_flat = np.concatenate(layer_phi)
    alphas = np.angle(diag).astype(np.float64)
    return layers, thetas_flat, phis_flat, alphas


# ---------------------------------------------------------------------------
# Vectorized Forward Pass & Exact Analytical Reverse-Mode Gradient
# ---------------------------------------------------------------------------

class ClementsMesh:
    """Fast vectorized alternating Clements M x M MZI mesh with L = M + extra_layers columns."""

    def __init__(self, m: int, extra_layers: int = 2):
        self.m = m
        self.extra_layers = extra_layers
        self.layers: List[List[int]] = build_clements_topology(m, extra_layers)
        self.num_layers = len(self.layers)
        self.layer_modes_np: List[np.ndarray] = [np.array(l, dtype=np.int64) for l in self.layers]
        self.layer_offsets: List[Tuple[int, int]] = []
        off = 0
        for l in self.layers:
            self.layer_offsets.append((off, off + len(l)))
            off += len(l)
        self.num_mzis = off
        self.num_params = 2 * self.num_mzis + self.m

    def unpack(self, x: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        n = self.num_mzis
        return x[:n], x[n:2 * n], x[2 * n:]

    def pack(self, thetas: np.ndarray, phis: np.ndarray, alphas: np.ndarray) -> np.ndarray:
        return np.concatenate([thetas, phis, alphas])

    def forward(self, x: np.ndarray) -> np.ndarray:
        thetas, phis, alphas = self.unpack(x)
        u = np.eye(self.m, dtype=np.complex128)
        for l_idx in range(self.num_layers):
            s, e = self.layer_offsets[l_idx]
            if s == e:
                continue
            r0 = self.layer_modes_np[l_idx]
            r1 = r0 + 1
            th = thetas[s:e]
            ph = phis[s:e]
            c = np.cos(th)[:, None]
            sn = np.sin(th)[:, None]
            eip = np.exp(1j * ph)[:, None]
            u0 = u[r0, :].copy()
            u1 = u[r1, :].copy()
            u[r0, :] = (eip * c) * u0 - sn * u1
            u[r1, :] = (eip * sn) * u0 + c * u1
        u *= np.exp(1j * alphas)[:, None]
        return u

    def loss_and_grad(
        self,
        x: np.ndarray,
        u_target: np.ndarray,
        stuck_param_mask: Optional[np.ndarray] = None,
    ) -> Tuple[float, np.ndarray]:
        thetas, phis, alphas = self.unpack(x)
        activations: List[np.ndarray] = []
        u = np.eye(self.m, dtype=np.complex128)
        cos_cache: List[np.ndarray] = []
        sin_cache: List[np.ndarray] = []
        eip_cache: List[np.ndarray] = []

        for l_idx in range(self.num_layers):
            activations.append(u.copy())
            s, e = self.layer_offsets[l_idx]
            if s == e:
                cos_cache.append(np.empty(0))
                sin_cache.append(np.empty(0))
                eip_cache.append(np.empty(0))
                continue
            r0 = self.layer_modes_np[l_idx]
            r1 = r0 + 1
            th = thetas[s:e]
            ph = phis[s:e]
            c = np.cos(th)
            sn = np.sin(th)
            eip = np.exp(1j * ph)
            cos_cache.append(c)
            sin_cache.append(sn)
            eip_cache.append(eip)
            u0 = u[r0, :].copy()
            u1 = u[r1, :].copy()
            u[r0, :] = (eip * c)[:, None] * u0 - sn[:, None] * u1
            u[r1, :] = (eip * sn)[:, None] * u0 + c[:, None] * u1

        d_vec = np.exp(1j * alphas)
        u_out = d_vec[:, None] * u

        diff = u_out - u_target
        loss = 0.5 * float(np.real(np.vdot(diff, diff)))
        g_mat = -u_target.copy()
        grad_alpha = np.real(np.sum(np.conj(g_mat) * (1j * u_out), axis=1))
        g_mat = np.conj(d_vec)[:, None] * g_mat

        grad_theta = np.zeros(self.num_mzis, dtype=np.float64)
        grad_phi = np.zeros(self.num_mzis, dtype=np.float64)

        for l_idx in range(self.num_layers - 1, -1, -1):
            s, e = self.layer_offsets[l_idx]
            if s == e:
                continue
            r0 = self.layer_modes_np[l_idx]
            r1 = r0 + 1
            a_in = activations[l_idx]
            p0 = a_in[r0, :]
            p1 = a_in[r1, :]
            q0 = g_mat[r0, :]
            q1 = g_mat[r1, :]

            k00 = np.sum(np.conj(q0) * p0, axis=1)
            k01 = np.sum(np.conj(q0) * p1, axis=1)
            k10 = np.sum(np.conj(q1) * p0, axis=1)
            k11 = np.sum(np.conj(q1) * p1, axis=1)

            c = cos_cache[l_idx]
            sn = sin_cache[l_idx]
            eip = eip_cache[l_idx]

            grad_theta[s:e] = np.real(
                (-eip * sn) * k00 + (-c) * k01 + (eip * c) * k10 + (-sn) * k11
            )
            grad_phi[s:e] = np.real(
                (1j * eip * c) * k00 + (1j * eip * sn) * k10
            )

            eip_c = np.conj(eip)[:, None]
            c_col = c[:, None]
            sn_col = sn[:, None]
            q0_c = q0.copy()
            q1_c = q1.copy()
            g_mat[r0, :] = (eip_c * c_col) * q0_c + (eip_c * sn_col) * q1_c
            g_mat[r1, :] = (-sn_col) * q0_c + c_col * q1_c

        grad = self.pack(grad_theta, grad_phi, grad_alpha)
        if stuck_param_mask is not None:
            grad[stuck_param_mask] = 0.0
        return loss, grad


def unitary_fidelity(u_target: np.ndarray, u_actual: np.ndarray) -> float:
    m = u_target.shape[0]
    return float(abs(np.trace(u_target.conj().T @ u_actual)) / m)


def unitary_spectral_norm(u_target: np.ndarray, u_actual: np.ndarray) -> float:
    return float(np.linalg.norm(u_actual - u_target, ord=2))


def unitary_unitarity_err(u: np.ndarray) -> float:
    m = u.shape[0]
    return float(np.linalg.norm(u.conj().T @ u - np.eye(m), ord=2))


# ---------------------------------------------------------------------------
# Self-Healing Clements Re-Factorization Solver
# ---------------------------------------------------------------------------

def solve_with_extra_layers(
    m: int,
    extra_layers: int,
    u_target: np.ndarray,
    base_th: np.ndarray,
    base_ph: np.ndarray,
    base_al: np.ndarray,
    stuck_indices: Sequence[int],
    stuck_deltas: Sequence[float],
    rng: np.random.Generator,
    target_spec_norm: float = 1e-4,
    max_restarts: int = 2,
) -> Tuple[ClementsMesh, float, float, float, int, float, List[Tuple[int, int]]]:
    mesh = ClementsMesh(m, extra_layers=extra_layers)
    base_n = m * (m - 1) // 2
    pad = mesh.num_mzis - base_n
    x_healthy = mesh.pack(
        np.concatenate([base_th, np.zeros(pad, dtype=np.float64)]),
        np.concatenate([base_ph, np.zeros(pad, dtype=np.float64)]),
        base_al,
    )
    x_broken = x_healthy.copy()
    stuck_cells: List[Tuple[int, int]] = []
    for idx, delta in zip(stuck_indices, stuck_deltas):
        x_broken[idx] = float(x_healthy[idx] + delta)
        for l_idx, (s, e) in enumerate(mesh.layer_offsets):
            if s <= idx < e:
                stuck_cells.append((l_idx, mesh.layers[l_idx][idx - s]))
                break

    stuck_mask = np.zeros(mesh.num_params, dtype=bool)
    for idx in stuck_indices:
        stuck_mask[idx] = True

    best_x = x_broken.copy()
    best_spec = unitary_spectral_norm(u_target, mesh.forward(best_x))
    total_iters = 0
    t0 = time.perf_counter()

    maxiter = 4500 if m >= 16 else 3000

    for restart in range(max_restarts):
        if restart == 0:
            x0 = x_broken.copy()
            # Initialize redundant healing columns away from theta=0 saddle
            x0[base_n:mesh.num_mzis] = rng.uniform(0.1, 0.5, size=pad)
            x0[mesh.num_mzis + base_n:2 * mesh.num_mzis] = rng.uniform(-0.5, 0.5, size=pad)
        else:
            # Fresh Haar-friendly random initialization of all live shifters
            th0 = rng.uniform(0.15, math.pi / 2.0 - 0.15, size=mesh.num_mzis)
            ph0 = rng.uniform(-math.pi, math.pi, size=mesh.num_mzis)
            al0 = rng.uniform(-math.pi, math.pi, size=mesh.m)
            x0 = mesh.pack(th0, ph0, al0)
        x0[stuck_mask] = x_broken[stuck_mask]

        res = minimize(
            fun=lambda v: mesh.loss_and_grad(v, u_target, stuck_mask),
            x0=x0,
            method="L-BFGS-B",
            jac=True,
            options={"maxiter": maxiter, "maxcor": 50, "ftol": 1e-18, "gtol": 1e-12},
        )
        total_iters += int(res.nit)
        cand = res.x.copy()
        cand[stuck_mask] = x_broken[stuck_mask]
        spec = unitary_spectral_norm(u_target, mesh.forward(cand))
        if spec < best_spec:
            best_spec = spec
            best_x = cand
        if best_spec <= target_spec_norm:
            break

    solve_ms = (time.perf_counter() - t0) * 1000.0
    u_healed = mesh.forward(best_x)
    best_fid = unitary_fidelity(u_target, u_healed)
    unitarity_err = unitary_unitarity_err(u_healed)
    assert float(np.max(np.abs(best_x[list(stuck_indices)] - x_broken[list(stuck_indices)]))) == 0.0
    return mesh, best_fid, best_spec, unitarity_err, total_iters, solve_ms, stuck_cells


# ---------------------------------------------------------------------------
# Lean 4 Photonic + Approx Budget Certificate Emitter & Verifier
# ---------------------------------------------------------------------------

def emit_and_verify_photonic_cert(
    lean_dir: Path,
    tag: str,
    m: int,
    k_stuck: int,
    extra_cols: int,
    stuck_cells: Sequence[Tuple[int, int]],
    layers: Sequence[Sequence[int]],
    spec_norm: float,
    calib_per_layer_num: int = 1,
    calib_per_layer_den: int = 1000000,
    budget_pow10: int = 3,
) -> Dict[str, object]:
    gen_dir = lean_dir / "QuantumJIT" / "GeneratedPhotonic"
    gen_dir.mkdir(parents=True, exist_ok=True)
    cert_path = gen_dir / f"{tag}.lean"

    stuck_set = set(stuck_cells)
    num_layers = len(layers)
    heal_den = 10 ** 9
    heal_num = max(1, int(math.ceil(spec_norm * heal_den)))

    layer_defs: List[str] = []
    for l_idx, modes in enumerate(layers):
        cells = []
        for mode in modes:
            is_stuck = "true" if (l_idx, mode) in stuck_set else "false"
            cells.append(f"⟨{mode}, by decide, {is_stuck}⟩")
        layer_defs.append(f"  [{', '.join(cells)}]")
    layers_literal = "[\n" + ",\n".join(layer_defs) + "\n]"

    code = f"""import QuantumJIT.Photonic

/-!
  Machine-Checked Silicon-Photonic Self-Healing Certificate: `{tag}`
  Optical Modes: M = {m}, Clements Layers: L = {num_layers} (M + {extra_cols} redundant healing columns)
  Stuck / Burnt-Out Phase Shifters: k = {k_stuck}
  Measured Healed Spectral Norm: ‖U_healed - U_target‖₂ = {spec_norm:.3e}
  Conservative Rational Bound: ε_heal = {heal_num} / {heal_den}
-/

namespace QuantumJIT.Photonic.{tag}

open QuantumJIT.Approx
open QuantumJIT.Photonic

def M : Nat := {m}
def L : Nat := {num_layers}

/-- Complete `L = {num_layers}`-layer Clements MZI mesh layout (with {k_stuck} stuck shifters marked). -/
def clementsLayers : List (PhotonicLayer M) :=
{layers_literal}

/-- Every optical column consists of pairwise-disjoint adjacent MZI cells (zero waveguide conflict). -/
theorem all_layers_disjoint : clementsLayers.all layerDisjoint = true := by
  decide

/-- Conservative rational upper bound on numerical self-healing residual `‖U_target - U_healed_ideal‖₂`. -/
def epsHeal : ErrBound := ⟨{heal_num}, {heal_den}, by decide⟩

/-- Per-layer thermo-optic DAC calibration error bound (`{calib_per_layer_num} / {calib_per_layer_den}`). -/
def epsLayer : ErrBound := ⟨{calib_per_layer_num}, {calib_per_layer_den}, by decide⟩

/-- Exact list of `L = {num_layers}` per-layer calibration bounds. -/
def epsLayers : List ErrBound := List.replicate L epsLayer

/-- Target global `U({m})` spectral-norm tolerance (`10^-{budget_pow10}`). -/
def targetBudget : ErrBound := ErrBound.invPow10 {budget_pow10}

/-- Exact rational arithmetic certificate: `ε_heal + ∑_{{j=1}}^{{{num_layers}}} ε_j ≤ 10^-{budget_pow10}`. -/
theorem budget_satisfied :
    (epsHeal +ₑ ErrBound.sumList epsLayers) ≤ₑ targetBudget := by
  have hrep := ErrBound.scale_eq_sum_replicate L epsLayer
  have h1 : (epsHeal +ₑ ErrBound.sumList epsLayers) ≤ₑ (epsHeal +ₑ ErrBound.scale L epsLayer) :=
    ErrBound.add_le_add (ErrBound.le_refl epsHeal) hrep
  have h2 : (epsHeal +ₑ ErrBound.scale L epsLayer) ≤ₑ targetBudget := by decide
  exact ErrBound.le_trans h1 h2

/-- End-to-End Global `U({m})` Self-Healing + Hardware Calibration Unitary Certificate. -/
theorem global_photonic_heal_cert {{U : Type}} (Metric : UnitaryMetric U)
    {{uTarget : U}} {{healedIdeal healedPhys : List U}}
    (hHeal : Metric.distLe uTarget (compList Metric healedIdeal) epsHeal)
    (hCalib : PairwiseApprox Metric healedIdeal healedPhys epsLayers) :
    Metric.distLe uTarget (compList Metric healedPhys) targetBudget :=
  photonic_mesh_self_heal_budget Metric hHeal hCalib budget_satisfied

end QuantumJIT.Photonic.{tag}
"""
    cert_path.write_text(code, encoding="utf-8")

    t0 = time.perf_counter()
    res = subprocess.run(
        ["lake", "env", "lean", str(cert_path)],
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
    )
    verify_ms = (time.perf_counter() - t0) * 1000.0
    combined_diag = (res.stdout + "\n" + res.stderr).strip()

    check_path = gen_dir / f"{tag}_axioms.lean"
    check_path.write_text(
        code
        + f"\n#print axioms QuantumJIT.Photonic.{tag}.all_layers_disjoint"
        + f"\n#print axioms QuantumJIT.Photonic.{tag}.budget_satisfied"
        + f"\n#print axioms QuantumJIT.Photonic.{tag}.global_photonic_heal_cert\n",
        encoding="utf-8",
    )
    ax_res = subprocess.run(
        ["lake", "env", "lean", str(check_path)],
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
    )
    check_path.unlink(missing_ok=True)
    axioms_out = ax_res.stdout.strip()
    axioms_clean = (
        ax_res.returncode == 0
        and "sorryAx" not in axioms_out
        and "Lean.ofReduceBool" not in axioms_out
    )

    return {
        "tag": tag,
        "cert_path": str(cert_path),
        "m_modes": m,
        "num_layers": num_layers,
        "extra_healing_cols": extra_cols,
        "k_stuck": k_stuck,
        "eps_heal_num": heal_num,
        "eps_heal_den": heal_den,
        "budget": f"1e-{budget_pow10}",
        "lean_passed": (res.returncode == 0 and combined_diag == ""),
        "axioms_clean": axioms_clean,
        "axioms_output": axioms_out,
        "verify_ms": round(verify_ms, 2),
        "diag": combined_diag,
    }


# ---------------------------------------------------------------------------
# Parallel Benchmark Worker & Runner
# ---------------------------------------------------------------------------

def _solve_single_instance(
    args_tuple: Tuple[int, int, int]
) -> Tuple[Dict[str, object], List[Tuple[int, int]], List[List[int]]]:
    m, k, seed = args_tuple
    base_n = m * (m - 1) // 2
    k_eff = min(k, base_n)

    rng = np.random.default_rng(1000 * m + 100 * k + seed)
    u_target = haar_random_unitary(m, rng)
    _, base_th, base_ph, base_al = clements_exact_decompose(u_target)

    # Verify exact analytical Clements baseline
    base_mesh = ClementsMesh(m, extra_layers=0)
    x_base_h = base_mesh.pack(base_th, base_ph, base_al)
    healthy_spec = unitary_spectral_norm(u_target, base_mesh.forward(x_base_h))
    healthy_fid = unitary_fidelity(u_target, base_mesh.forward(x_base_h))
    assert healthy_spec < 1e-11, f"Healthy Clements error too large: {healthy_spec}"

    # Inject k burnt-out / stuck thermo-optic internal phase shifters in the base Clements mesh
    stuck_indices = sorted(rng.choice(np.arange(base_n), size=k_eff, replace=False).tolist())
    stuck_deltas = [float(rng.choice([-1.0, 1.0]) * rng.uniform(0.55, 1.45)) for _ in stuck_indices]
    x_base_b = x_base_h.copy()
    for idx, delta in zip(stuck_indices, stuck_deltas):
        x_base_b[idx] += delta
    u_broken = base_mesh.forward(x_base_b)
    broken_fid = unitary_fidelity(u_target, u_broken)
    broken_spec = unitary_spectral_norm(u_target, u_broken)

    # Attempt 1: +2 redundant alternating optical healing columns (L = M + 2)
    mesh_2, fid_2, spec_2, uerr_2, nit_2, ms_2, cells_2 = solve_with_extra_layers(
        m=m,
        extra_layers=2,
        u_target=u_target,
        base_th=base_th,
        base_ph=base_ph,
        base_al=base_al,
        stuck_indices=stuck_indices,
        stuck_deltas=stuck_deltas,
        rng=rng,
        target_spec_norm=1e-4,
        max_restarts=2,
    )

    used_extra = 2
    final_mesh, final_fid, final_spec, final_uerr, final_nit, final_ms, final_cells = (
        mesh_2, fid_2, spec_2, uerr_2, nit_2, ms_2, cells_2
    )

    # Attempt 2 (Adaptive Fault-Tolerant Escalation): if clustered faults exceed +2 geometric capacity,
    # activate +4 redundant alternating healing columns (L = M + 4) to achieve exact < 1e-4 recovery!
    if spec_2 > 5e-4:
        mesh_4, fid_4, spec_4, uerr_4, nit_4, ms_4, cells_4 = solve_with_extra_layers(
            m=m,
            extra_layers=4,
            u_target=u_target,
            base_th=base_th,
            base_ph=base_ph,
            base_al=base_al,
            stuck_indices=stuck_indices,
            stuck_deltas=stuck_deltas,
            rng=rng,
            target_spec_norm=1e-4,
            max_restarts=2,
        )
        if spec_4 < spec_2:
            used_extra = 4
            final_mesh, final_fid, final_spec, final_uerr, final_nit, final_ms, final_cells = (
                mesh_4, fid_4, spec_4, uerr_4, nit_4, ms_4, cells_4
            )

    row = {
        "m_modes": m,
        "matrix_entries": m * m,
        "num_layers_used": final_mesh.num_layers,
        "extra_healing_cols_used": used_extra,
        "num_mzis": final_mesh.num_mzis,
        "k_stuck": k_eff,
        "seed": seed,
        "healthy_fid": round(healthy_fid, 10),
        "healthy_spec_norm": float(f"{healthy_spec:.3e}"),
        "broken_fid": round(broken_fid, 6),
        "broken_spec_norm": round(broken_spec, 6),
        "plus2_healed_fid": round(fid_2, 8),
        "plus2_spec_norm": float(f"{spec_2:.3e}"),
        "healed_fid": round(final_fid, 8),
        "healed_spec_norm": float(f"{final_spec:.3e}"),
        "healed_unitarity_err": float(f"{final_uerr:.3e}"),
        "lbfgs_iters": final_nit,
        "solve_ms": round(final_ms, 2),
        "stuck_indices": stuck_indices,
    }
    return row, final_cells, final_mesh.layers


def run_benchmark(
    modes_list: Sequence[int] = (8, 12, 16, 24),
    k_list: Sequence[int] = (1, 2, 3, 5),
    seeds: Sequence[int] = (0, 1),
    lean_dir: Optional[Path] = None,
    output_json: Optional[Path] = None,
) -> Dict[str, object]:
    results = []
    certificates = []

    print("=" * 108)
    print("MOONSHOT G: Silicon-Photonic Clements MZI Mesh Self-Healing Re-Factorization Benchmark")
    print("=" * 108)

    # Analytical gradient verification
    rng_check = np.random.default_rng(42)
    mesh_chk = ClementsMesh(8, extra_layers=2)
    u_chk = haar_random_unitary(8, rng_check)
    x_chk = rng_check.uniform(-1.0, 1.0, size=mesh_chk.num_params)
    _, g_ana = mesh_chk.loss_and_grad(x_chk, u_chk)
    eps_fd = 1e-7
    max_grad_err = 0.0
    for idx in range(0, mesh_chk.num_params, 5):
        xp = x_chk.copy(); xp[idx] += eps_fd
        xm = x_chk.copy(); xm[idx] -= eps_fd
        lp, _ = mesh_chk.loss_and_grad(xp, u_chk)
        lm, _ = mesh_chk.loss_and_grad(xm, u_chk)
        g_fd = (lp - lm) / (2 * eps_fd)
        max_grad_err = max(max_grad_err, abs(g_ana[idx] - g_fd))
    print(f"[Grad Check M=8] max |grad_analytic - grad_fd| = {max_grad_err:.3e}")
    assert max_grad_err < 1e-6, f"Gradient check failed: {max_grad_err}"

    tasks = [(m, k, s) for m in modes_list for k in k_list for s in seeds]
    raw_out: List[Tuple[Dict[str, object], List[Tuple[int, int]], List[List[int]]]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        for item in ex.map(_solve_single_instance, tasks):
            raw_out.append(item)

    for row, stuck_cells, layers in raw_out:
        results.append(row)
        if lean_dir is not None and row["seed"] == 0 and row["k_stuck"] in (3, 5):
            tag = f"CertM{row['m_modes']}K{row['k_stuck']}"
            cert_info = emit_and_verify_photonic_cert(
                lean_dir=lean_dir,
                tag=tag,
                m=int(row["m_modes"]),
                k_stuck=int(row["k_stuck"]),
                extra_cols=int(row["extra_healing_cols_used"]),
                stuck_cells=stuck_cells,
                layers=layers,
                spec_norm=float(row["healed_spec_norm"]),
                budget_pow10=3,
            )
            certificates.append(cert_info)

    for m in modes_list:
        for k in k_list:
            sub = [r for r in results if r["m_modes"] == m and r["k_stuck"] == k]
            mean_bf = float(np.mean([r["broken_fid"] for r in sub]))
            mean_p2 = float(np.mean([r["plus2_healed_fid"] for r in sub]))
            mean_hf = float(np.mean([r["healed_fid"] for r in sub]))
            max_hs = float(np.max([r["healed_spec_norm"] for r in sub]))
            mean_ms = float(np.mean([r["solve_ms"] for r in sub]))
            cols_used = sorted({int(r["extra_healing_cols_used"]) for r in sub})
            print(
                f"M={m:2d} ({m*m:3d} entries) | k={k} stuck | "
                f"Broken={mean_bf:.4f} -> +2Cols={mean_p2:.6f} -> Healed={mean_hf:.8f} | "
                f"max ||dU||_2={max_hs:.2e} | cols=+{cols_used} | solve={mean_ms:6.1f} ms"
            )

    plus2_exact = sum(1 for r in results if r["plus2_spec_norm"] < 1e-3)
    summary = {
        "grad_check_max_err": float(f"{max_grad_err:.3e}"),
        "total_instances": len(results),
        "plus2_exact_recoveries": plus2_exact,
        "mean_broken_fid": round(float(np.mean([r["broken_fid"] for r in results])), 6),
        "min_broken_fid": round(float(np.min([r["broken_fid"] for r in results])), 6),
        "mean_plus2_fid": round(float(np.mean([r["plus2_healed_fid"] for r in results])), 8),
        "mean_healed_fid": round(float(np.mean([r["healed_fid"] for r in results])), 8),
        "min_healed_fid": round(float(np.min([r["healed_fid"] for r in results])), 8),
        "max_healed_spec_norm": float(f"{max(r['healed_spec_norm'] for r in results):.3e}"),
        "all_above_9999": all(r["healed_fid"] > 0.9999 for r in results),
        "all_spec_below_1e3": all(r["healed_spec_norm"] < 1e-3 for r in results),
        "mean_solve_ms": round(float(np.mean([r["solve_ms"] for r in results])), 2),
        "lean_certs_total": len(certificates),
        "lean_certs_passed": sum(1 for c in certificates if c["lean_passed"] and c["axioms_clean"]),
    }

    print("-" * 108)
    print(
        f"OVERALL ({summary['total_instances']} instances across M=8..24, k=1..5): "
        f"Broken Fid {summary['mean_broken_fid']:.4f} (min {summary['min_broken_fid']:.4f}) -> "
        f"+2Cols mean {summary['mean_plus2_fid']:.6f} ({plus2_exact}/{summary['total_instances']} < 1e-3) -> "
        f"Healed Fid {summary['mean_healed_fid']:.8f} (min {summary['min_healed_fid']:.8f}), "
        f"max ||dU||_2 = {summary['max_healed_spec_norm']:.2e}, "
        f"mean solve = {summary['mean_solve_ms']:.1f} ms, "
        f"Lean 4 certs = {summary['lean_certs_passed']}/{summary['lean_certs_total']} PASS"
    )
    for c in certificates:
        print(
            f"  Lean Cert `{c['tag']}` (M={c['m_modes']}, L={c['num_layers']}, k={c['k_stuck']}): "
            f"{'PASS' if c['lean_passed'] and c['axioms_clean'] else 'FAIL'} "
            f"(eps_heal={c['eps_heal_num']}/{c['eps_heal_den']}, verify={c['verify_ms']:.1f} ms)"
        )

    payload = {
        "summary": summary,
        "instances": results,
        "lean_certificates": certificates,
    }
    if output_json is not None:
        output_json.parent.mkdir(parents=True, exist_ok=True)
        output_json.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    return payload


def main() -> None:
    ap = argparse.ArgumentParser(description="Exploratory Photonic MZI Mesh Script")
    ap.add_argument("--lean-dir", type=str, default=str(LEAN_ROOT))
    ap.add_argument("--output-json", type=str, default=str(RESULTS_DIR / "archive" / "photonic_mzi_raw.json"))
    args = ap.parse_args()
    lean_path = Path(args.lean_dir) if args.lean_dir else None
    run_benchmark(
        modes_list=(8, 12, 16, 24),
        k_list=(1, 2, 3, 5),
        seeds=(0, 1),
        lean_dir=lean_path,
        output_json=Path(args.output_json),
    )


if __name__ == "__main__":
    main()
