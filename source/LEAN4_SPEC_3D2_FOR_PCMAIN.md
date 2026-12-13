# LEAN4_SPEC_3D2_FOR_PCMAIN: Block 3D-2 theorem signatures for `eriksson-prog-spine`

**For:** `pc-main` (GPT-6.3 Astra xhigh + Claude Fable 5.2) · **From:** msi `ym-wall3d-unsal-adiabatic` · 2026-12-13
**Status:** STAGED. Rule #10 Gemini Gate pending. Do not deposit to airr.science before the gate.
**Wall tag:** 3D-2. These theorems are one-loop, algebraic, or conditional. **None of them moves the 4D continuum mass gap.**

## Compile status (honest)
- The file below (`lean/Wall3D2Spec.lean`) **typechecks with 0 errors and 22 `sorry`s**.
- It was compiled with `lake env lean` in an existing Mathlib workspace on **Lean v4.34.1**. This machine has no Mathlib build for v4.36.0, and the spine `repo/` pins v4.29.0-rc6 with no Mathlib build.
- Names used: `Real.sin/cos`, `Int.fract`, `Matrix.mulVec`, `ZMod`, `HasSum`, `Finset.Ico`. They should be stable, but re-check them on 4.36.0.
- Already fully proven (no `sorry`): `B4_eq_sq`, `B4_symm`, `rg_exponent`, `rg_two_loop_exponent`.
- **No axioms are introduced.** The open problem is a `def … : Prop` (`NoGapClosureAlongL`), never an `axiom`.

## Formalization priority and proof hints

| Priority | Theorem(s) | Difficulty | Route |
|---|---|---|---|
| P1 | `B4_deriv2`, `Pgpy_center`, `Pgpy_zn`, `gammaLoc_su2`, `gammaLoc_su3`, `su2_local_lt_global`, `rg_*`, `mixed_action_quadratic`, `abs_tr_sq_eq_adj` | easy | `ring`/`norm_num`; `Real.sin_pi_div_two`, `Real.sin_pi_div_three`; π bounds from `Real.pi_gt_d2`, `Real.pi_lt_d2`. For `Pgpy_zn` use Raabe: `Polynomial.sum_bernoulli`-style multiplication theorem, or a direct finite sum |
| P1 | `cos_series_B4` | medium | Mathlib `hasSum_one_div_nat_pow_mul_cos` with k = 2, plus `bernoulliFun` 4 = B4 |
| P2 | `hessGPY_eigen`, `hessDT_eigen`, `cycleLap_eigen`, `local_threshold` | medium | circulant diagonalization: write cos(2πp(j−s)/N) via `Complex.exp`, sum geometric series over roots of unity (`IsPrimitiveRoot.geom_sum_eq_zero`). For `hessGPY_eigen` use the finite Fourier identity Σ_k B₂(k/N) cos(2πpk/N) = 1/(2N sin²(πp/N)). That is the discrete analogue of `hasSum_one_div_nat_pow_mul_cos` with k = 1; prove it by summing that series over residues mod N |
| P2 | `sum_csc_sq`, `prod_mass_sq` | medium | `sum_csc_sq`: classical (roots of Chebyshev U_{N−1}). `prod_mass_sq`: ∏ 2 sin(πp/N) = N, Mathlib-adjacent via cyclotomic evaluation at 1 |
| P3 | `sin_sq_lower` → `su2_global_threshold` | medium–hard | replicate `su2_global_certificate`: `Real.sin_le`/Taylor lower bounds S₇ and C₆, provable by iterated integration of `Real.cos_le_one`. Split at s = 2/5. The resulting polynomial positivity on intervals is via `nlinarith`/`polyrith` with the certificate's Bernstein bisection, or `interval_cases` on dyadic subintervals |
| P4 | `su3_certificate` → `su3_global_threshold` | **hard (computer-assisted)** | replay the 1489-box rational certificate. Recommended: a verified rational interval-arithmetic checker evaluated by `decide` (kernel; **no `native_decide`**), with box data exported from `su3_global_certificate.py`. Plus 4 Hessian-patch lemmas (Taylor with `taylor_mean_remainder_lagrange` in 2D along segments). If this is too heavy, keep it as a documented `sorry` with the Python certificate as the oracle. **Do not turn it into an axiom** |
| — | `DebyeScreening`, `NoGapClosureAlongL` | not formalizable now | definitions only. They record the conditional nature of Thm 2 and the open Thm 3 |

## Statement ↔ verifier map
| Lean | Python (verify_3d2_exact.py / su3_global_certificate.py) |
|---|---|
| `B4_*`, `cos_series_B4` | Bernoulli block; N1 numerics |
| `Pgpy_center`, `Pgpy_zn` | "V_GPY(center)", "V_GPY(Z_N point)" |
| `hessGPY_eigen`, `hessDT_eigen` | `hess_gpy`, `hess_dt`, `fourier_rational_basis` checks |
| `gammaLoc_*`, `local_threshold` | `gamma_loc` table |
| `sin_sq_lower`, `su2_global_threshold` | `su2_global_certificate` (7 PASS lines) |
| `su3_certificate`, `su3_split_value`, `su3_global_threshold` | `su3_global_certificate.certify`, `exact_zero_checks` |
| `abs_tr_sq_eq_adj`, `mixed_action_quadratic` | `adjoint_character_identity`, `naive_continuum_quadratic_forms` |
| `cycleLap_eigen`, `prod_mass_sq`, `monopole_fractions` | dual-photon block |
| `rg_exponent`, `rg_two_loop_exponent` | `rg_constants` |

## Source (`lean/Wall3D2Spec.lean`)
```lean
/-
  Wall3D2Spec.lean  --  Block 3D-2 (Wall 3) theorem SIGNATURES for pc-main (Astra / Fable).
  Every `sorry` is a formalization target.  Statements are exactly those verified in
  verify_3d2_exact.py (zero-float, 109/109 PASS) and su3_global_certificate.py.
  Wall tag: 3D-2.  Does NOT move the 4D continuum mass gap (see report section 0).
-/
import Mathlib

open Real Finset

noncomputable section

namespace YM.Wall3D2

/-! ## 0. Bernoulli polynomials (real functions) -/

/-- `B₄(x) = x⁴ - 2x³ + x² - 1/30`. -/
def B4 (x : ℝ) : ℝ := x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30
/-- `B₂(x) = x² - x + 1/6`. -/
def B2 (x : ℝ) : ℝ := x ^ 2 - x + 1 / 6

theorem B4_eq_sq (x : ℝ) : B4 x = x ^ 2 * (1 - x) ^ 2 - 1 / 30 := by unfold B4; ring

theorem B4_symm (x : ℝ) : B4 (1 - x) = B4 x := by unfold B4; ring

theorem B4_deriv2 (x : ℝ) : deriv (deriv B4) x = 12 * B2 x := by
  sorry

/-- Fourier representation behind the GPY potential (Mathlib: `hasSum_one_div_nat_pow_mul_cos`). -/
theorem cos_series_B4 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => Real.cos (2 * π * (n + 1) * x) / ((n : ℝ) + 1) ^ 4)
      (-(π ^ 4 / 3) * B4 x) := by
  sorry

/-! ## 1. Theorem 1: GPY potential, Hessians at the Z_N point, thresholds -/

/-- equally spaced eigen-fractions of the Z_N-symmetric holonomy -/
def zn (N : ℕ) (j : Fin N) : ℝ := (j : ℝ) / N - ((N : ℝ) - 1) / (2 * N)

/-- `P(x) = L⁴ V_GPY / π² = (2/3) Σ_{i,j} B₄({xᵢ - xⱼ})`. -/
def Pgpy {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (2 / 3) * ∑ i, ∑ j, B4 (Int.fract (x i - x j))

theorem Pgpy_center (N : ℕ) : Pgpy (fun _ : Fin N => (0 : ℝ)) = -(N : ℝ) ^ 2 / 45 := by
  sorry

theorem Pgpy_zn (N : ℕ) (hN : 1 ≤ N) : Pgpy (zn N) = -1 / (45 * (N : ℝ) ^ 2) := by
  sorry

/-- `L⁴ · Hess_θ V_GPY` at the Z_N point: `4 ×` graph Laplacian with weights `B₂({x_a - x_b})`. -/
def hessGPY (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun a b =>
  if a = b then ∑ c ∈ (univ.erase a), 4 * B2 (Int.fract (zn N a - zn N c))
  else -4 * B2 (Int.fract (zn N a - zn N b))

/-- `L⁴ · Hess_θ` of `|Tr Ωᵏ|²` at the Z_N point: `2k² (C_k - N·[N∣k]·I)`. -/
def hessDT (N k : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun a b =>
  2 * (k : ℝ) ^ 2 * Real.cos (2 * π * k * (zn N a - zn N b))
    - (if a = b ∧ N ∣ k then 2 * (k : ℝ) ^ 2 * N else 0)

/-- real Fourier vectors (eigenvectors of every circulant at the Z_N point) -/
def fourierCos (N p : ℕ) (s : ℝ) : Fin N → ℝ := fun j => Real.cos (2 * π * p * ((j : ℝ) - s) / N)

theorem hessGPY_eigen (N p : ℕ) (hp1 : 1 ≤ p) (hpN : p < N) (s : ℝ) :
    (hessGPY N).mulVec (fourierCos N p s)
      = (-(2 / (N : ℝ)) * (1 / Real.sin (π * p / N) ^ 2 - 1 / 3)) • fourierCos N p s := by
  sorry

theorem hessGPY_neg_def (N p : ℕ) (hp1 : 1 ≤ p) (hpN : p < N) :
    -(2 / (N : ℝ)) * (1 / Real.sin (π * p / N) ^ 2 - 1 / 3) < 0 := by
  sorry

/-- number of `±k ≡ p (mod N)` hits -/
def hits (N p k : ℕ) : ℝ :=
  (if (p : ZMod N) = k then 1 else 0) + (if (p : ZMod N) = -(k : ZMod N) then 1 else 0)

theorem hessDT_eigen (N p k : ℕ) (hp1 : 1 ≤ p) (hpN : p < N) (hk : ¬ N ∣ k) (s : ℝ) :
    (hessDT N k).mulVec (fourierCos N p s) = ((N : ℝ) * k ^ 2 * hits N p k) • fourierCos N p s := by
  sorry

/-- sharp LOCAL threshold `γ_k^loc = c_k^loc / π²` -/
def gammaLoc (N k : ℕ) : ℝ :=
  2 / ((N : ℝ) ^ 2 * (k : ℝ) ^ 2 * (if 2 * k = N then 2 else 1)) * (1 / Real.sin (π * k / N) ^ 2 - 1 / 3)

theorem gammaLoc_su2 : gammaLoc 2 1 = 1 / 6 := by sorry
theorem gammaLoc_su3 : gammaLoc 3 1 = 2 / 9 := by sorry

/-- local stability: mode `p = k` (and `N-k`) of the total Hessian is positive iff `γ_k > γ_k^loc` -/
theorem local_threshold (N k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) (γ : ℝ) :
    0 < (N : ℝ) * k ^ 2 * hits N k k * γ + (-(2 / (N : ℝ)) * (1 / Real.sin (π * k / N) ^ 2 - 1 / 3))
      ↔ gammaLoc N k < γ := by
  sorry

/-- exact trace identity (rational for every N) -/
theorem sum_csc_sq (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Ico 1 N, 1 / Real.sin (π * p / N) ^ 2 = ((N : ℝ) ^ 2 - 1) / 3 := by
  sorry

/-! ### Theorem 1 — GLOBAL, SU(2).  `η = c/π⁴`; `s = 1/2 - θ/π`. -/

/-- `L⁴ V_tot / π²` for SU(2) up to an additive constant. -/
def V2 (η s : ℝ) : ℝ := η * (4 * Real.sin (π * s) ^ 2) + (4 / 3) * (1 / 4 - s ^ 2) ^ 2

/-- key analytic inequality (certified in Q by Bernstein bisection, `su2_global_certificate`) -/
theorem sin_sq_lower {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    16 * s ^ 2 * (1 / 2 - s ^ 2) ≤ Real.sin (π * s) ^ 2 := by
  sorry

theorem su2_global_threshold (c : ℝ) :
    π ^ 4 / 48 < c ↔ ∀ s ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), s ≠ 0 → V2 (c / π ^ 4) 0 < V2 (c / π ^ 4) s := by
  sorry

theorem su2_local_lt_global : π ^ 2 / 6 < π ^ 4 / 48 := by
  sorry

/-! ### Theorem 1 — GLOBAL, SU(3).  Alcove gaps `(a, b, 1-a-b)`. -/

def D3 (a b : ℝ) : ℝ := 3 + 2 * (Real.cos (2 * π * a) + Real.cos (2 * π * b) + Real.cos (2 * π * (a + b)))
def P3 (a b : ℝ) : ℝ := (2 / 3) * (3 * B4 0 + 2 * (B4 a + B4 b + B4 (a + b)))
def alcove3 : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

/-- computer-assisted (su3_global_certificate.py: 1489 rational boxes + 4 Hessian patches) -/
theorem su3_certificate : ∀ q ∈ alcove3, 0 ≤ 5 / 162 * D3 q.1 q.2 + P3 q.1 q.2 + 1 / 405 := by
  sorry

theorem su3_split_value : 5 / 162 * D3 0 (1 / 2) + P3 0 (1 / 2) + 1 / 405 = 0 := by
  sorry

theorem su3_global_threshold (c : ℝ) :
    5 * π ^ 4 / 162 < c ↔
      ∀ q ∈ alcove3, q ≠ (1 / 3, 1 / 3) →
        c / π ^ 4 * D3 (1 / 3) (1 / 3) + P3 (1 / 3) (1 / 3) < c / π ^ 4 * D3 q.1 q.2 + P3 q.1 q.2 := by
  sorry

/-! ### Block-3B bridge -/

/-- `|Tr U|² = χ_adj(U) + 1` on the maximal torus (Laurent identity) -/
theorem abs_tr_sq_eq_adj {N : ℕ} (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ‖∑ i, z i‖ ^ 2 = ((N : ℝ) - 1) + (∑ i, ∑ j, if i = j then (0 : ℝ) else ((z i) * star (z j)).re) + 1 := by
  sorry

/-- naive continuum limit of the mixed action: `β_eff = β_F + 2 β_A` -/
theorem mixed_action_quadratic {N : ℕ} (a : Fin N → ℝ) (ha : ∑ i, a i = 0) :
    (1 / (N : ℝ) ^ 2) * (∑ i, ∑ j, (a i - a j) ^ 2) / 2 = 2 * ((1 / (2 * (N : ℝ))) * ∑ i, a i ^ 2) := by
  sorry

/-! ## 2. Theorem 2: affine roots, dual photons (algebraic layer only) -/

/-- Laplacian of the N-cycle = affine Cartan matrix of `A_{N-1}^{(1)}` = dual-photon mass matrix -/
def cycleLap (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun a b =>
  (if a = b then 2 else 0) - (if (b : ℕ) = ((a : ℕ) + 1) % N then 1 else 0)
    - (if (a : ℕ) = ((b : ℕ) + 1) % N then 1 else 0)

theorem cycleLap_eigen (N p : ℕ) (hN : 2 ≤ N) (s : ℝ) :
    (cycleLap N).mulVec (fourierCos N p s) = (4 * Real.sin (π * p / N) ^ 2) • fourierCos N p s := by
  sorry

theorem prod_mass_sq (N : ℕ) (hN : 2 ≤ N) :
    ∏ p ∈ Ico 1 N, 4 * Real.sin (π * p / N) ^ 2 = (N : ℝ) ^ 2 := by
  sorry

/-- at the Z_N holonomy every monopole-instanton carries `1/N` of `8π²/g²` -/
theorem monopole_fractions (N : ℕ) (hN : 1 ≤ N) (i : Fin N) :
    (if (i : ℕ) + 1 < N then zn N ⟨N - 1 - i, by omega⟩ - zn N ⟨N - 1 - (i + 1), by omega⟩
      else 1 - (zn N ⟨N - 1, by omega⟩ - zn N ⟨0, by omega⟩)) = 1 / N := by
  sorry

/-- CONDITIONAL (Brydges–Federbush / Göpfert–Mack type): an abstract Debye-screening hypothesis
    for the effective multi-component Coulomb gas implies exponential clustering.  The derivation
    of that effective gas from 4D YM on ℝ³×S¹ is NOT formalized (and not rigorous in the literature). -/
structure DebyeScreening (corr : ℝ → ℝ) : Prop where
  decay : ∃ m C : ℝ, 0 < m ∧ ∀ r ≥ 0, |corr r| ≤ C * Real.exp (-m * r)

/-! ## 3. Theorem 3: RG constants and the OPEN continuity hypothesis -/

theorem rg_exponent (N : ℕ) (hN : 1 ≤ N) : ((11 * N : ℚ) / 3) / N = 11 / 3 := by
  field_simp

theorem rg_two_loop_exponent (N : ℕ) (hN : 1 ≤ N) :
    ((34 * N ^ 2 : ℚ) / 3) / (2 * N * ((11 * N : ℚ) / 3)) = 17 / 11 := by
  field_simp; ring

/-- The open problem, stated as a `Prop` (NOT an axiom).  `gap L` = spectral gap (in units of Λ)
    of the center-stabilized theory on ℝ³ × S¹_L.  NB: at small L the semiclassical gap is
    `m_γ ~ Λ (LΛ)^{5/6} × logs → 0`, so the correct target is "no closure at any finite L" plus a
    uniform lower bound for large L — not a uniform bound on (0, ∞). -/
def NoGapClosureAlongL (gap : ℝ → ℝ) : Prop :=
  (∀ L > 0, 0 < gap L) ∧ ∃ Δ₀ > 0, ∃ L₀ > 0, ∀ L ≥ L₀, Δ₀ ≤ gap L

end YM.Wall3D2
```
