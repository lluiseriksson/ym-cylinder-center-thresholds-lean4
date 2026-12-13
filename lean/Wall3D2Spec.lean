/-
  Wall3D2Spec.lean  --  Block 3D-2 (Wall 3): exact one-loop center-stabilization thresholds
  for double-trace deformed SU(N) Yang-Mills on ℝ³ × S¹_L.

  Every statement of the original specification (22 `sorry`s) is proved here.
  0 sorry, 0 custom axioms, no `native_decide` (see `AuditAxioms.lean`).

  Scope: these are one-loop, algebraic, or conditional statements.
  NONE of them moves the 4D continuum mass gap, which remains open; the open
  hypothesis is recorded as a `def … : Prop` (`NoGapClosureAlongL`), never as an axiom.

  Generic lemmas (finite trigonometric sums, the analytic inequalities behind the
  two global thresholds) live in `Wall3D2/`.
-/
import Wall3D2.TrigBounds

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

theorem B4_hasDerivAt (x : ℝ) : HasDerivAt B4 (4 * x ^ 3 - 6 * x ^ 2 + 2 * x) x := by
  have h := (((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul 2)).add
    (hasDerivAt_pow 2 x)).sub_const (1 / 30)
  have hf : B4 = (fun y : ℝ => y ^ 4 - 2 * y ^ 3 + y ^ 2 - 1 / 30) := rfl
  rw [hf]
  convert h using 1
  norm_num
  ring

theorem B4_deriv2 (x : ℝ) : deriv (deriv B4) x = 12 * B2 x := by
  have h1 : deriv B4 = fun y : ℝ => 4 * y ^ 3 - 6 * y ^ 2 + 2 * y :=
    funext fun y => (B4_hasDerivAt y).deriv
  rw [h1]
  have h := (((hasDerivAt_pow 3 x).const_mul 4).sub ((hasDerivAt_pow 2 x).const_mul 6)).add
    ((hasDerivAt_id x).const_mul 2)
  have h2 : HasDerivAt (fun y : ℝ => 4 * y ^ 3 - 6 * y ^ 2 + 2 * y) (12 * B2 x) x := by
    convert h using 1
    · funext y; simp
    · unfold B2
      norm_num
      ring
  exact h2.deriv

/-- Fourier representation behind the GPY potential (Mathlib: `hasSum_one_div_nat_pow_mul_cos`). -/
theorem cos_series_B4 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => Real.cos (2 * π * (n + 1) * x) / ((n : ℝ) + 1) ^ 4)
      (-(π ^ 4 / 3) * B4 x) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 2) (by norm_num) hx
  have hb3 : bernoulli 3 = 0 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_three]
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  have hb : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 2))).eval x = B4 x := by
    unfold B4
    simp only [show 2 * 2 = 4 from rfl, Polynomial.bernoulli, Finset.sum_range_succ,
      Finset.sum_range_zero, Polynomial.map_add, Polynomial.map_monomial, Polynomial.eval_add,
      Polynomial.eval_monomial, bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4, zero_add]
    norm_num [Nat.choose]
    ring
  rw [hb] at h
  have h' := (hasSum_nat_add_iff' 1).2 h
  convert h' using 1
  · funext n
    push_cast
    ring
  · simp [Nat.factorial]
    ring

/-! ## 1. Theorem 1: GPY potential, Hessians at the Z_N point, thresholds -/

/-- equally spaced eigen-fractions of the Z_N-symmetric holonomy -/
def zn (N : ℕ) (j : Fin N) : ℝ := (j : ℝ) / N - ((N : ℝ) - 1) / (2 * N)

/-- `P(x) = L⁴ V_GPY / π² = (2/3) Σ_{i,j} B₄({xᵢ - xⱼ})`. -/
def Pgpy {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (2 / 3) * ∑ i, ∑ j, B4 (Int.fract (x i - x j))

theorem Pgpy_center (N : ℕ) : Pgpy (fun _ : Fin N => (0 : ℝ)) = -(N : ℝ) ^ 2 / 45 := by
  unfold Pgpy B4
  simp
  ring

theorem zn_sub (N : ℕ) (i j : Fin N) :
    zn N i - zn N j = (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) / N := by
  unfold zn
  push_cast
  ring

theorem fract_grid (N k : ℕ) (hk : k < N) : Int.fract (((k : ℤ) : ℝ) / N) = (k : ℝ) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [Int.cast_natCast]
  exact Int.fract_eq_self.2 ⟨by positivity, by rw [div_lt_one hN]; exact_mod_cast hk⟩

theorem fract_shift (N : ℕ) (hN : 0 < N) (m : ℤ) :
    Int.fract ((((m + N : ℤ)) : ℝ) / N) = Int.fract ((m : ℝ) / N) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have e : (((m + N : ℤ)) : ℝ) / N = (m : ℝ) / N + 1 := by push_cast; field_simp
  rw [e, Int.fract_add_one]

theorem Pgpy_zn (N : ℕ) (hN : 1 ≤ N) : Pgpy (zn N) = -1 / (45 * (N : ℝ) ^ 2) := by
  have hN0 : 0 < N := hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  unfold Pgpy
  have hrow : ∀ i : Fin N, ∑ j : Fin N, B4 (Int.fract (zn N i - zn N j))
      = -1 / (30 * (N : ℝ) ^ 3) := by
    intro i
    simp_rw [zn_sub]
    rw [Aux.sum_fin_sub_periodic N (fun m : ℤ => B4 (Int.fract ((m : ℝ) / N)))
      (fun m => by simp only [fract_shift N hN0 m]) i]
    rw [← Aux.sum_B4_div N hN0]
    refine sum_congr rfl fun k hk => ?_
    rw [fract_grid N k (mem_range.1 hk)]
    rfl
  rw [sum_congr rfl fun i _ => hrow i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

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

theorem sin_grid_ne_zero (N p : ℕ) (hp1 : 1 ≤ p) (hpN : p < N) : Real.sin (π * p / N) ≠ 0 := by
  intro h0
  have h := (Aux.sin_pi_mul_div_eq_zero_iff N (by omega) (p : ℤ)).1 (by exact_mod_cast h0)
  have := Int.le_of_dvd (by omega) h
  omega

theorem hessGPY_eigen (N p : ℕ) (hp1 : 1 ≤ p) (hpN : p < N) (s : ℝ) :
    (hessGPY N).mulVec (fourierCos N p s)
      = (-(2 / (N : ℝ)) * (1 / Real.sin (π * p / N) ^ 2 - 1 / 3)) • fourierCos N p s := by
  have hN0 : 0 < N := by omega
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hsin := sin_grid_ne_zero N p hp1 hpN
  funext a
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  -- step 1: Laplacian form
  have step1 : ∑ b, hessGPY N a b * fourierCos N p s b
      = ∑ b, 4 * B2 (Int.fract (zn N a - zn N b)) * (fourierCos N p s a - fourierCos N p s b) := by
    have hterm : ∀ b : Fin N, hessGPY N a b * fourierCos N p s b
        = 4 * B2 (Int.fract (zn N a - zn N b)) * (fourierCos N p s a - fourierCos N p s b)
          + (if a = b then (∑ c ∈ (univ.erase a), 4 * B2 (Int.fract (zn N a - zn N c)))
                * fourierCos N p s a
              else -4 * B2 (Int.fract (zn N a - zn N b)) * fourierCos N p s a) := by
      intro b
      unfold hessGPY
      split_ifs with h
      · subst h; ring
      · ring
    rw [sum_congr rfl fun b _ => hterm b, sum_add_distrib]
    have hz : ∑ b : Fin N,
        (if a = b then (∑ c ∈ (univ.erase a), 4 * B2 (Int.fract (zn N a - zn N c)))
            * fourierCos N p s a
          else -4 * B2 (Int.fract (zn N a - zn N b)) * fourierCos N p s a) = 0 := by
      rw [← add_sum_erase univ _ (mem_univ a), ite_eq_left rfl]
      have : ∀ b ∈ univ.erase a,
          (if a = b then (∑ c ∈ (univ.erase a), 4 * B2 (Int.fract (zn N a - zn N c)))
              * fourierCos N p s a
            else -4 * B2 (Int.fract (zn N a - zn N b)) * fourierCos N p s a)
          = -4 * B2 (Int.fract (zn N a - zn N b)) * fourierCos N p s a := by
        intro b hb
        rw [ite_eq_right (fun h => (ne_of_mem_erase hb) h.symm)]
      rw [sum_congr rfl this, sum_mul, ← sum_add_distrib]
      exact sum_eq_zero fun b _ => by ring
    rw [hz, add_zero]
  rw [step1]
  -- step 2: circulant re-indexing
  set θ : ℝ := 2 * π * p / N with hθ
  set φ : ℝ := 2 * π * p * ((a : ℝ) - s) / N with hφ
  let g : ℤ → ℝ := fun m =>
    4 * B2 (Int.fract ((m : ℝ) / N)) * (Real.cos φ - Real.cos (φ + m * (-θ)))
  have hg : ∀ m, g (m + N) = g m := by
    intro m
    simp only [g]
    rw [fract_shift N hN0 m]
    have e : φ + ((m + N : ℤ) : ℝ) * (-θ) = φ + m * (-θ) - (p : ℕ) * (2 * π) := by
      rw [hθ]; push_cast; field_simp; ring
    rw [e, Real.cos_sub_nat_mul_two_pi]
  have hterm : ∀ b : Fin N,
      4 * B2 (Int.fract (zn N a - zn N b)) * (fourierCos N p s a - fourierCos N p s b)
        = g ((a : ℤ) - (b : ℤ)) := by
    intro b
    simp only [g]
    rw [zn_sub]
    unfold fourierCos
    congr 3
    rw [hφ, hθ]
    push_cast
    field_simp
    ring
  rw [sum_congr rfl fun b _ => hterm b, Aux.sum_fin_sub_periodic N g hg a]
  have hk : ∀ k ∈ range N, g (k : ℤ)
      = 4 * Real.cos φ * (((k : ℝ) / N) ^ 2 - (k : ℝ) / N + 1 / 6)
        - 4 * ((((k : ℝ) / N) ^ 2 - (k : ℝ) / N + 1 / 6) * Real.cos (φ + k * (-θ))) := by
    intro k hk
    simp only [g]
    rw [fract_grid N k (mem_range.1 hk), Int.cast_natCast]
    unfold B2
    ring
  have hs' : Real.sin (-θ / 2) ≠ 0 := by
    rw [show -θ / 2 = -(π * p / N) by rw [hθ]; ring, Real.sin_neg]
    exact neg_ne_zero.mpr hsin
  rw [sum_congr rfl hk, sum_sub_distrib, ← mul_sum, ← mul_sum, Aux.sum_B2_div N hN0,
    Aux.sum_B2_cos N hN0 (-θ) φ (-(p : ℤ)) (by rw [hθ]; push_cast; field_simp) hs']
  rw [show -θ / 2 = -(π * p / N) by rw [hθ]; ring, Real.sin_neg, neg_sq]
  unfold fourierCos
  rw [← hφ]
  field_simp
  ring

theorem hessGPY_neg_def (N p : ℕ) (hp1 : 1 ≤ p) (hpN : p < N) :
    -(2 / (N : ℝ)) * (1 / Real.sin (π * p / N) ^ 2 - 1 / 3) < 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsin := sin_grid_ne_zero N p hp1 hpN
  have hpos : 0 < Real.sin (π * p / N) ^ 2 := by positivity
  have hle : Real.sin (π * p / N) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have h1 : 1 ≤ 1 / Real.sin (π * p / N) ^ 2 := by
    rw [le_div_iff₀ hpos]; linarith
  have h2 : 0 < 2 / (N : ℝ) := by positivity
  nlinarith

/-- number of `±k ≡ p (mod N)` hits -/
def hits (N p k : ℕ) : ℝ :=
  (if (p : ZMod N) = k then 1 else 0) + (if (p : ZMod N) = -(k : ZMod N) then 1 else 0)

theorem hits_eq (N p k : ℕ) :
    hits N p k = (if (N : ℤ) ∣ (p : ℤ) - k then 1 else 0)
      + (if (N : ℤ) ∣ -((k : ℤ) + p) then 1 else 0) := by
  unfold hits
  have h1 : ((p : ZMod N) = k) ↔ (N : ℤ) ∣ (p : ℤ) - k := by
    rw [← Int.cast_natCast p, ← Int.cast_natCast k, ZMod.intCast_eq_intCast_iff_dvd_sub,
      dvd_sub_comm]
  have h2 : ((p : ZMod N) = -(k : ZMod N)) ↔ (N : ℤ) ∣ -((k : ℤ) + p) := by
    rw [← Int.cast_natCast p, ← Int.cast_natCast k, ← Int.cast_neg,
      ZMod.intCast_eq_intCast_iff_dvd_sub, show -(k : ℤ) - p = -((k : ℤ) + p) by ring]
  simp only [h1, h2]

theorem hessDT_eigen (N p k : ℕ) (hp1 : 1 ≤ p) (hpN : p < N) (hk : ¬ N ∣ k) (s : ℝ) :
    (hessDT N k).mulVec (fourierCos N p s) = ((N : ℝ) * k ^ 2 * hits N p k) • fourierCos N p s := by
  have hN0 : 0 < N := by omega
  have hN' : (N : ℝ) ≠ 0 := by positivity
  funext a
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  set φ : ℝ := 2 * π * p * ((a : ℝ) - s) / N with hφ
  have hterm : ∀ b : Fin N, hessDT N k a b * fourierCos N p s b
      = (k : ℝ) ^ 2 * Real.cos (2 * π * ((k : ℝ) * a - p * s) / N
            + (b : ℕ) * (2 * π * (((p : ℤ) - k : ℤ) : ℝ) / N))
        + (k : ℝ) ^ 2 * Real.cos (2 * π * ((k : ℝ) * a + p * s) / N
            + (b : ℕ) * (2 * π * ((-((k : ℤ) + p) : ℤ) : ℝ) / N)) := by
    intro b
    unfold hessDT fourierCos
    have hno : ¬ (a = b ∧ N ∣ k) := fun h => hk h.2
    rw [ite_eq_right hno, sub_zero, zn_sub]
    have hx : 2 * π * ((k : ℝ) * a - p * s) / N + (b : ℕ) * (2 * π * (((p : ℤ) - k : ℤ) : ℝ) / N)
        = 2 * π * k * ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / N) + 2 * π * p * ((b : ℝ) - s) / N := by
      push_cast; field_simp; ring
    have hy : 2 * π * ((k : ℝ) * a + p * s) / N
          + (b : ℕ) * (2 * π * ((-((k : ℤ) + p) : ℤ) : ℝ) / N)
        = 2 * π * k * ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / N) - 2 * π * p * ((b : ℝ) - s) / N := by
      push_cast; field_simp; ring
    rw [hx, hy, Real.cos_add, Real.cos_sub]
    ring
  rw [sum_congr rfl fun b _ => hterm b, sum_add_distrib, ← mul_sum, ← mul_sum,
    Fin.sum_univ_eq_sum_range
      (fun b : ℕ => Real.cos (2 * π * ((k : ℝ) * a - p * s) / N
        + (b : ℕ) * (2 * π * (((p : ℤ) - k : ℤ) : ℝ) / N))) N,
    Fin.sum_univ_eq_sum_range
      (fun b : ℕ => Real.cos (2 * π * ((k : ℝ) * a + p * s) / N
        + (b : ℕ) * (2 * π * ((-((k : ℤ) + p) : ℤ) : ℝ) / N))) N,
    Aux.sum_cos_roots N hN0, Aux.sum_cos_roots N hN0, hits_eq]
  have hc1 : (N : ℤ) ∣ (p : ℤ) - k →
      Real.cos (2 * π * ((k : ℝ) * a - p * s) / N) = Real.cos φ := by
    rintro ⟨q, hq⟩
    have hq' : (p : ℝ) - k = N * q := by exact_mod_cast hq
    have e : 2 * π * ((k : ℝ) * a - p * s) / N = φ - ((q * (a : ℕ) : ℤ) : ℝ) * (2 * π) := by
      rw [hφ]
      have : (k : ℝ) = p - N * q := by linarith
      rw [this]; push_cast; field_simp; ring
    rw [e, Real.cos_sub_int_mul_two_pi]
  have hc2 : (N : ℤ) ∣ -((k : ℤ) + p) →
      Real.cos (2 * π * ((k : ℝ) * a + p * s) / N) = Real.cos φ := by
    rintro ⟨q, hq⟩
    have hq' : -((k : ℝ) + p) = N * q := by exact_mod_cast hq
    have e : 2 * π * ((k : ℝ) * a + p * s) / N = -(φ + ((q * (a : ℕ) : ℤ) : ℝ) * (2 * π)) := by
      rw [hφ]
      have : (k : ℝ) = -p - N * q := by linarith
      rw [this]; push_cast; field_simp; ring
    rw [e, Real.cos_neg, Real.cos_add_int_mul_two_pi]
  unfold fourierCos
  rw [← hφ]
  split_ifs with h1 h2 h2
  · rw [hc1 h1, hc2 h2]; ring
  · rw [hc1 h1]; ring
  · rw [hc2 h2]; ring
  · ring

/-- sharp LOCAL threshold `γ_k^loc = c_k^loc / π²` -/
def gammaLoc (N k : ℕ) : ℝ :=
  2 / ((N : ℝ) ^ 2 * (k : ℝ) ^ 2 * (if 2 * k = N then 2 else 1)) * (1 / Real.sin (π * k / N) ^ 2 - 1 / 3)

theorem gammaLoc_su2 : gammaLoc 2 1 = 1 / 6 := by
  unfold gammaLoc
  have e : π * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = π / 2 := by push_cast; ring
  rw [e, Real.sin_pi_div_two]
  norm_num

theorem sin_sq_pi_div_three : Real.sin (π / 3) ^ 2 = 3 / 4 := by
  rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem gammaLoc_su3 : gammaLoc 3 1 = 2 / 9 := by
  unfold gammaLoc
  have e : π * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = π / 3 := by push_cast; ring
  rw [e, sin_sq_pi_div_three]
  norm_num

/-- local stability: mode `p = k` (and `N-k`) of the total Hessian is positive iff `γ_k > γ_k^loc` -/
theorem local_threshold (N k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) (γ : ℝ) :
    0 < (N : ℝ) * k ^ 2 * hits N k k * γ + (-(2 / (N : ℝ)) * (1 / Real.sin (π * k / N) ^ 2 - 1 / 3))
      ↔ gammaLoc N k < γ := by
  have hN0 : 0 < N := by omega
  have hN : (0 : ℝ) < N := by exact_mod_cast hN0
  have hk : (0 : ℝ) < k := by exact_mod_cast hk1
  have hhits : hits N k k = (if 2 * k = N then 2 else 1) := by
    rw [hits_eq]
    have h1 : (N : ℤ) ∣ (k : ℤ) - k := by simp
    have h2 : ((N : ℤ) ∣ -((k : ℤ) + k)) ↔ 2 * k = N := by
      rw [dvd_neg]
      constructor
      · intro h
        have := Int.le_of_dvd (by omega) h
        omega
      · intro h
        exact ⟨1, by omega⟩
    rw [ite_eq_left h1]
    by_cases h : 2 * k = N
    · rw [ite_eq_left (h2.2 h), ite_eq_left h]; norm_num
    · rw [ite_eq_right (fun h' => h (h2.1 h')), ite_eq_right h]; norm_num
  unfold gammaLoc
  rw [hhits]
  generalize (1 / Real.sin (π * k / N) ^ 2 - 1 / 3) = X
  obtain ⟨m, hm, hm0⟩ : ∃ m : ℝ, (if 2 * k = N then (2 : ℝ) else 1) = m ∧ 0 < m := by
    by_cases h : 2 * k = N
    · exact ⟨2, by rw [ite_eq_left h], by norm_num⟩
    · exact ⟨1, by rw [ite_eq_right h], by norm_num⟩
  rw [hm]
  have hpos : 0 < (N : ℝ) ^ 2 * (k : ℝ) ^ 2 * m := by positivity
  have e1 : (N : ℝ) * k ^ 2 * m * γ + -(2 / (N : ℝ)) * X
      = (γ * ((N : ℝ) ^ 2 * (k : ℝ) ^ 2 * m) - 2 * X) / N := by
    field_simp
    ring
  have e2 : 2 / ((N : ℝ) ^ 2 * (k : ℝ) ^ 2 * m) * X = (2 * X) / ((N : ℝ) ^ 2 * (k : ℝ) ^ 2 * m) := by
    ring
  rw [e1, e2, div_pos_iff_of_pos_right hN, sub_pos, div_lt_iff₀ hpos]

/-- exact trace identity (rational for every N) -/
theorem sum_csc_sq (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Ico 1 N, 1 / Real.sin (π * p / N) ^ 2 = ((N : ℝ) ^ 2 - 1) / 3 :=
  Aux.sum_inv_sin_sq N hN

/-! ### Theorem 1 — GLOBAL, SU(2).  `η = c/π⁴`; `s = 1/2 - θ/π`. -/

/-- `L⁴ V_tot / π²` for SU(2) up to an additive constant. -/
def V2 (η s : ℝ) : ℝ := η * (4 * Real.sin (π * s) ^ 2) + (4 / 3) * (1 / 4 - s ^ 2) ^ 2

/-- key analytic inequality (cross-checked in Q by Bernstein bisection, `su2_global_certificate`) -/
theorem sin_sq_lower {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    16 * s ^ 2 * (1 / 2 - s ^ 2) ≤ Real.sin (π * s) ^ 2 :=
  Aux.sin_sq_lower_aux hs.1 hs.2

theorem su2_global_threshold (c : ℝ) :
    π ^ 4 / 48 < c ↔ ∀ s ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), s ≠ 0 → V2 (c / π ^ 4) 0 < V2 (c / π ^ 4) s := by
  have hpi4 : 0 < π ^ 4 := by positivity
  have hη : π ^ 4 / 48 < c ↔ 1 / 48 < c / π ^ 4 := by
    rw [lt_div_iff₀ hpi4]
    constructor <;> intro h <;> linarith
  rw [hη]
  generalize c / π ^ 4 = η
  have hV0 : V2 η 0 = 1 / 12 := by unfold V2; simp; norm_num
  constructor
  · intro h s hs hs0
    rw [hV0]
    unfold V2
    have habs : |s| ≤ 1 / 2 := abs_le.2 hs
    have hpos : 0 < |s| := abs_pos.2 hs0
    have hsq : Real.sin (π * s) ^ 2 = Real.sin (π * |s|) ^ 2 := by
      rcases abs_cases s with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
      · rw [h1, mul_neg, Real.sin_neg, neg_sq]
    have hlow := sin_sq_lower (s := |s|) ⟨hpos.le, habs⟩
    rw [sq_abs, ← hsq] at hlow
    have hsinpos : 0 < Real.sin (π * |s|) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hS : 0 < Real.sin (π * s) ^ 2 := by rw [hsq]; positivity
    nlinarith [mul_pos hS (by linarith : (0 : ℝ) < η - 1 / 48)]
  · intro h
    have h1 := h (1 / 2) ⟨by norm_num, le_refl _⟩ (by norm_num)
    rw [hV0] at h1
    unfold V2 at h1
    rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two] at h1
    norm_num at h1
    linarith

theorem su2_local_lt_global : π ^ 2 / 6 < π ^ 4 / 48 := by
  have h := Real.pi_gt_three
  have h2 : (9 : ℝ) < π ^ 2 := by nlinarith
  nlinarith

/-! ### Theorem 1 — GLOBAL, SU(3).  Alcove gaps `(a, b, 1-a-b)`. -/

def D3 (a b : ℝ) : ℝ := 3 + 2 * (Real.cos (2 * π * a) + Real.cos (2 * π * b) + Real.cos (2 * π * (a + b)))
def P3 (a b : ℝ) : ℝ := (2 / 3) * (3 * B4 0 + 2 * (B4 a + B4 b + B4 (a + b)))
def alcove3 : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

theorem D3_eq_gap (a b : ℝ) : D3 a b = Aux.Dgap a b (1 - a - b) := by
  unfold D3 Aux.Dgap
  rw [show 2 * π * (1 - a - b) = 2 * π - 2 * π * (a + b) by ring, Real.cos_two_pi_sub]

theorem P3_eq_gap (a b : ℝ) : P3 a b = Aux.Pgap a b (1 - a - b) := by
  unfold P3 Aux.Pgap Aux.b4 B4
  ring

/-- SU(3) global certificate at `η* = 5/162`.  Proved analytically (Weyl-sector reduction to
    one-variable inequalities, see `Wall3D2/TrigBounds.lean`); independently cross-checked by the
    zero-float rational branch-and-bound `su3_global_certificate.py`. -/
theorem su3_certificate : ∀ q ∈ alcove3, 0 ≤ 5 / 162 * D3 q.1 q.2 + P3 q.1 q.2 + 1 / 405 := by
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  simp only at ha hb hab ⊢
  rw [D3_eq_gap, P3_eq_gap]
  exact Aux.gap_cert ha hb (by linarith) (by ring)

theorem su3_split_value : 5 / 162 * D3 0 (1 / 2) + P3 0 (1 / 2) + 1 / 405 = 0 := by
  unfold D3 P3 B4
  rw [show 2 * π * (0 : ℝ) = 0 by ring, show 2 * π * (0 + 1 / 2 : ℝ) = π by ring,
    show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_zero, Real.cos_pi]
  norm_num

theorem D3_center : D3 (1 / 3) (1 / 3) = 0 := by
  unfold D3
  rw [show 2 * π * (1 / 3 : ℝ) = π - π / 3 by ring,
    show 2 * π * (1 / 3 + 1 / 3 : ℝ) = π / 3 + π by ring, Real.cos_pi_sub, Real.cos_add_pi,
    Real.cos_pi_div_three]
  norm_num

theorem P3_center : P3 (1 / 3) (1 / 3) = -1 / 405 := by
  unfold P3 B4
  norm_num

theorem su3_global_threshold (c : ℝ) :
    5 * π ^ 4 / 162 < c ↔
      ∀ q ∈ alcove3, q ≠ (1 / 3, 1 / 3) →
        c / π ^ 4 * D3 (1 / 3) (1 / 3) + P3 (1 / 3) (1 / 3) < c / π ^ 4 * D3 q.1 q.2 + P3 q.1 q.2 := by
  have hpi4 : 0 < π ^ 4 := by positivity
  have hη : 5 * π ^ 4 / 162 < c ↔ 5 / 162 < c / π ^ 4 := by
    rw [lt_div_iff₀ hpi4]
    constructor <;> intro h <;> linarith
  rw [hη, D3_center, P3_center]
  generalize c / π ^ 4 = η
  constructor
  · rintro h ⟨a, b⟩ ⟨ha, hb, hab⟩ hne
    simp only at ha hb hab ⊢
    have hcert := su3_certificate (a, b) ⟨ha, hb, hab⟩
    simp only at hcert
    have hD0 : 0 ≤ D3 a b := by
      rw [D3_eq_gap]; exact Aux.gap_D_nonneg ha hb (by linarith) (by ring)
    have hDpos : 0 < D3 a b := by
      rcases eq_or_lt_of_le hD0 with h0 | h0
      · exfalso
        rw [D3_eq_gap] at h0
        obtain ⟨h1, h2, _⟩ := Aux.gap_D_zero ha hb (by linarith) (by ring) h0.symm
        exact hne (by rw [h1, h2])
      · exact h0
    nlinarith [mul_pos hDpos (by linarith : (0 : ℝ) < η - 5 / 162)]
  · intro h
    have h1 := h (0, 1 / 2) ⟨le_refl _, by norm_num, by norm_num⟩
      (by intro h'; have := congrArg Prod.fst h'; norm_num at this)
    have h2 := su3_split_value
    simp only at h1
    have hD : D3 0 (1 / 2) = 1 := by
      unfold D3
      rw [show 2 * π * (0 : ℝ) = 0 by ring, show 2 * π * (0 + 1 / 2 : ℝ) = π by ring,
        show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_zero, Real.cos_pi]
      norm_num
    rw [hD] at h1 h2
    linarith

theorem su3_local_lt_global : 2 * π ^ 2 / 9 < 5 * π ^ 4 / 162 := by
  have h := Real.pi_gt_three
  have h2 : (9 : ℝ) < π ^ 2 := by nlinarith
  nlinarith

/-! ### Block-3B bridge -/

/-- `|Tr U|² = χ_adj(U) + 1` on the maximal torus (Laurent identity) -/
theorem abs_tr_sq_eq_adj {N : ℕ} (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ‖∑ i, z i‖ ^ 2 = ((N : ℝ) - 1) + (∑ i, ∑ j, if i = j then (0 : ℝ) else ((z i) * star (z j)).re) + 1 := by
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = (w * star w).re := by
    intro w
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsq, star_sum, Finset.sum_mul_sum, Complex.re_sum]
  simp_rw [Complex.re_sum]
  have h2 : ∀ i j : Fin N, (z i * star (z j)).re
      = (if i = j then (1 : ℝ) else 0) + (if i = j then (0 : ℝ) else (z i * star (z j)).re) := by
    intro i j
    split_ifs with h
    · subst h
      rw [← hsq, hz]
      norm_num
    · simp
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => h2 i j]
  simp_rw [Finset.sum_add_distrib]
  simp
  ring

/-- naive continuum limit of the mixed action: `β_eff = β_F + 2 β_A` -/
theorem mixed_action_quadratic {N : ℕ} (a : Fin N → ℝ) (ha : ∑ i, a i = 0) :
    (1 / (N : ℝ) ^ 2) * (∑ i, ∑ j, (a i - a j) ^ 2) / 2 = 2 * ((1 / (2 * (N : ℝ))) * ∑ i, a i ^ 2) := by
  have key : ∑ i, ∑ j, (a i - a j) ^ 2 = 2 * (N : ℝ) * ∑ i, a i ^ 2 - 2 * (∑ i, a i) ^ 2 := by
    have h : ∀ i j : Fin N, (a i - a j) ^ 2 = a i ^ 2 - 2 * (a i * a j) + a j ^ 2 := by
      intro i j; ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  rw [key, ha]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (N : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-! ## 2. Theorem 2: affine roots, dual photons (algebraic layer only) -/

/-- Laplacian of the N-cycle = affine Cartan matrix of `A_{N-1}^{(1)}` = dual-photon mass matrix -/
def cycleLap (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun a b =>
  (if a = b then 2 else 0) - (if (b : ℕ) = ((a : ℕ) + 1) % N then 1 else 0)
    - (if (a : ℕ) = ((b : ℕ) + 1) % N then 1 else 0)

theorem pred_mod_iff (N a n : ℕ) (ha : a < N) (hn : n < N) :
    a = (n + 1) % N ↔ n = (a + N - 1) % N := by
  have key : (a + N - 1) % N = if a = 0 then N - 1 else a - 1 := by
    split_ifs with h
    · subst h
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [show a + N - 1 = (a - 1) + N by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  rw [key]
  rcases Nat.lt_or_ge (n + 1) N with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs with h0 <;> omega
  · have hn1 : n + 1 = N := by omega
    rw [hn1, Nat.mod_self]
    split_ifs with h0 <;> omega

theorem cycleLap_eigen (N p : ℕ) (hN : 2 ≤ N) (s : ℝ) :
    (cycleLap N).mulVec (fourierCos N p s) = (4 * Real.sin (π * p / N) ^ 2) • fourierCos N p s := by
  have hN0 : 0 < N := by omega
  have hN' : (N : ℝ) ≠ 0 := by positivity
  funext a
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  let f : ℕ → ℝ := fun n => Real.cos (2 * π * p * ((n : ℝ) - s) / N)
  have hfmod : ∀ n : ℕ, f (n % N) = f n := by
    intro n
    simp only [f]
    have hdm : (n : ℝ) = ((n % N : ℕ) : ℝ) + (N : ℝ) * ((n / N : ℕ) : ℝ) := by
      have := Nat.mod_add_div n N
      exact_mod_cast this.symm
    have e : 2 * π * p * ((n : ℝ) - s) / N
        = 2 * π * p * (((n % N : ℕ) : ℝ) - s) / N + ((p * (n / N) : ℕ) : ℝ) * (2 * π) := by
      rw [hdm]; push_cast; field_simp; ring
    rw [e, Real.cos_add_nat_mul_two_pi]
  let F : ℕ → ℝ := fun n => ((if (a : ℕ) = n then (2 : ℝ) else 0)
      - (if n = ((a : ℕ) + 1) % N then 1 else 0)
      - (if (a : ℕ) = (n + 1) % N then 1 else 0)) * f n
  have hterm : ∀ b : Fin N, cycleLap N a b * fourierCos N p s b = F (b : ℕ) := by
    intro b
    unfold cycleLap fourierCos
    simp only [F, f, Fin.ext_iff]
  rw [sum_congr rfl fun b _ => hterm b, Fin.sum_univ_eq_sum_range F N]
  have h3 : ∀ n ∈ range N, F n
      = (if n = (a : ℕ) then 2 * f n else 0) - (if n = ((a : ℕ) + 1) % N then f n else 0)
          - (if n = ((a : ℕ) + N - 1) % N then f n else 0) := by
    intro n hn
    have hiff := pred_mod_iff N a n a.isLt (mem_range.1 hn)
    have hsymm : ((a : ℕ) = n) ↔ n = (a : ℕ) := eq_comm
    simp only [F, hiff, hsymm]
    split_ifs <;> ring
  rw [sum_congr rfl h3, sum_sub_distrib, sum_sub_distrib, sum_ite_eq' (range N),
    sum_ite_eq' (range N), sum_ite_eq' (range N)]
  rw [ite_eq_left (mem_range.2 a.isLt), ite_eq_left (mem_range.2 (Nat.mod_lt _ hN0)),
    ite_eq_left (mem_range.2 (Nat.mod_lt _ hN0)), hfmod, hfmod]
  simp only [f]
  unfold fourierCos
  set x : ℝ := 2 * π * p * ((a : ℝ) - s) / N with hx
  set θ : ℝ := 2 * π * p / N with hθ
  have e1 : 2 * π * p * ((((a : ℕ) + 1 : ℕ) : ℝ) - s) / N = x + θ := by
    rw [hx, hθ]; push_cast; ring
  have e2 : 2 * π * p * ((((a : ℕ) + N - 1 : ℕ) : ℝ) - s) / N = (x - θ) + (p : ℕ) * (2 * π) := by
    rw [hx, hθ, Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  rw [e1, e2, Real.cos_add_nat_mul_two_pi, Real.cos_add, Real.cos_sub]
  have h4 : Real.cos θ = 1 - 2 * Real.sin (π * p / N) ^ 2 := by
    have h := Real.cos_two_mul (π * p / N)
    have h' := Real.cos_sq_add_sin_sq (π * p / N)
    rw [show 2 * (π * p / N) = θ by rw [hθ]; ring] at h
    nlinarith
  rw [h4]
  ring

theorem prod_mass_sq (N : ℕ) (hN : 2 ≤ N) :
    ∏ p ∈ Ico 1 N, 4 * Real.sin (π * p / N) ^ 2 = (N : ℝ) ^ 2 :=
  Aux.prod_four_sin_sq N hN

/-- at the Z_N holonomy every monopole-instanton carries `1/N` of `8π²/g²` -/
theorem monopole_fractions (N : ℕ) (hN : 1 ≤ N) (i : Fin N) :
    (if (i : ℕ) + 1 < N then zn N ⟨N - 1 - i, by omega⟩ - zn N ⟨N - 1 - (i + 1), by omega⟩
      else 1 - (zn N ⟨N - 1, by omega⟩ - zn N ⟨0, by omega⟩)) = 1 / N := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  unfold zn
  split_ifs with h
  · simp only
    have e : N - 1 - (i : ℕ) = (N - 1 - ((i : ℕ) + 1)) + 1 := by omega
    rw [e]
    push_cast
    field_simp
    ring
  · simp only
    rw [Nat.cast_sub hN]
    push_cast
    field_simp
    ring

/-! ### Dual-photon mass ratios (affine Cartan spectrum) for N = 3, 4, 6 -/

theorem massSq_su3 : 4 * Real.sin (π * (1 : ℕ) / (3 : ℕ)) ^ 2 = 3
    ∧ 4 * Real.sin (π * (2 : ℕ) / (3 : ℕ)) ^ 2 = 3 := by
  have e1 : π * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = π / 3 := by push_cast; ring
  have e2 : π * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = π - π / 3 := by push_cast; ring
  rw [e1, e2, Real.sin_pi_sub, sin_sq_pi_div_three]
  norm_num

theorem sin_sq_pi_div_four : Real.sin (π / 4) ^ 2 = 1 / 2 := by
  rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem massSq_su4 : 4 * Real.sin (π * (1 : ℕ) / (4 : ℕ)) ^ 2 = 2
    ∧ 4 * Real.sin (π * (2 : ℕ) / (4 : ℕ)) ^ 2 = 4
    ∧ 4 * Real.sin (π * (3 : ℕ) / (4 : ℕ)) ^ 2 = 2 := by
  have e1 : π * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = π / 4 := by push_cast; ring
  have e2 : π * ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = π / 2 := by push_cast; ring
  have e3 : π * ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = π - π / 4 := by push_cast; ring
  rw [e1, e2, e3, Real.sin_pi_sub, sin_sq_pi_div_four, Real.sin_pi_div_two]
  norm_num

theorem massSq_su6 : 4 * Real.sin (π * (1 : ℕ) / (6 : ℕ)) ^ 2 = 1
    ∧ 4 * Real.sin (π * (2 : ℕ) / (6 : ℕ)) ^ 2 = 3
    ∧ 4 * Real.sin (π * (3 : ℕ) / (6 : ℕ)) ^ 2 = 4
    ∧ 4 * Real.sin (π * (4 : ℕ) / (6 : ℕ)) ^ 2 = 3
    ∧ 4 * Real.sin (π * (5 : ℕ) / (6 : ℕ)) ^ 2 = 1 := by
  have e1 : π * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π / 6 := by push_cast; ring
  have e2 : π * ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π / 3 := by push_cast; ring
  have e3 : π * ((3 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π / 2 := by push_cast; ring
  have e4 : π * ((4 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π - π / 3 := by push_cast; ring
  have e5 : π * ((5 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = π - π / 6 := by push_cast; ring
  rw [e1, e2, e3, e4, e5, Real.sin_pi_sub, Real.sin_pi_sub, sin_sq_pi_div_three,
    Real.sin_pi_div_six, Real.sin_pi_div_two]
  norm_num

/-- CONDITIONAL (Brydges–Federbush / Göpfert–Mack type): an abstract Debye-screening hypothesis
    for the effective multi-component Coulomb gas implies exponential clustering.  The derivation
    of that effective gas from 4D YM on ℝ³×S¹ is NOT formalized (and not rigorous in the literature). -/
structure DebyeScreening (corr : ℝ → ℝ) : Prop where
  decay : ∃ m C : ℝ, 0 < m ∧ ∀ r ≥ 0, |corr r| ≤ C * Real.exp (-m * r)

/-! ## 3. Theorem 3: RG constants and the OPEN continuity hypothesis -/

theorem rg_exponent (N : ℕ) (hN : 1 ≤ N) : ((11 * N : ℚ) / 3) / N = 11 / 3 := by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp

theorem rg_two_loop_exponent (N : ℕ) (hN : 1 ≤ N) :
    ((34 * N ^ 2 : ℚ) / 3) / (2 * N * ((11 * N : ℚ) / 3)) = 17 / 11 := by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp
  ring

/-- two-loop map `S₀ ↦ S₀ + (17/11) log(11/(6 S₀))`; `log(N L Λ / 2π) = -(3/11) · twoLoopMap S₀`. -/
def twoLoopMap (S : ℝ) : ℝ := S + 17 / 11 * Real.log (11 / (6 * S))

theorem twoLoopMap_hasDerivAt {S : ℝ} (hS : 0 < S) :
    HasDerivAt twoLoopMap (1 - 17 / (11 * S)) S := by
  have h1 : HasDerivAt (fun x : ℝ => 11 / (6 * x)) (-(11 * 6) / (6 * S) ^ 2) S := by
    have h := (hasDerivAt_const S (11 : ℝ)).div ((hasDerivAt_id S).const_mul 6)
      (by positivity : (6 : ℝ) * S ≠ 0)
    convert h using 1
    · funext x; simp
    · simp
  have h2 := h1.log (by positivity : (11 : ℝ) / (6 * S) ≠ 0)
  have h3 := (hasDerivAt_id S).add (h2.const_mul (17 / 11))
  have hf : twoLoopMap = fun x : ℝ => id x + 17 / 11 * Real.log (11 / (6 * x)) := rfl
  rw [hf]
  convert h3 using 1
  field_simp
  ring

/-- the two-loop relation between `L` and `S₀` is stationary exactly at `S₀ = 17/11` -/
theorem twoLoop_breakdown {S : ℝ} (hS : 0 < S) : 1 - 17 / (11 * S) = 0 ↔ S = 17 / 11 := by
  have h : (11 : ℝ) * S ≠ 0 := by positivity
  rw [sub_eq_zero, eq_div_iff h]
  constructor <;> intro h' <;> linarith

/-- below `S₀ = 17/11` the two-loop map runs backwards -/
theorem twoLoop_deriv_neg {S : ℝ} (hS : 0 < S) (h : S < 17 / 11) : 1 - 17 / (11 * S) < 0 := by
  have h' : (0 : ℝ) < 11 * S := by positivity
  rw [sub_neg, lt_div_iff₀ h']
  linarith

/-- The open problem, stated as a `Prop` (NOT an axiom).  `gap L` = spectral gap (in units of Λ)
    of the center-stabilized theory on ℝ³ × S¹_L.  NB: at small L the semiclassical gap is
    `m_γ ~ Λ (LΛ)^{5/6} × logs → 0`, so the correct target is "no closure at any finite L" plus a
    uniform lower bound for large L — not a uniform bound on (0, ∞). -/
def NoGapClosureAlongL (gap : ℝ → ℝ) : Prop :=
  (∀ L > 0, 0 < gap L) ∧ ∃ Δ₀ > 0, ∃ L₀ > 0, ∀ L ≥ L₀, Δ₀ ≤ gap L

end YM.Wall3D2
