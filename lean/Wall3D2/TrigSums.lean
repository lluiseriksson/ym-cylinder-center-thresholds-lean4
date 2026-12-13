/-
  Wall3D2/TrigSums.lean
  Finite trigonometric sums over roots of unity:
  * `sum_cos_roots`      : `∑_{b<N} cos(c + 2π m b/N) = N cos c · [N ∣ m]`
  * `sum_B2_cos`         : `∑_{k<N} B₂(k/N) cos(φ + kθ) = cos φ / (2N sin²(θ/2))`
  * `sum_inv_sin_sq`     : `∑_{p=1}^{N-1} csc²(πp/N) = (N² - 1)/3`
  * `prod_four_sin_sq`   : `∏_{p=1}^{N-1} 4 sin²(πp/N) = N²`
-/
import Wall3D2.PowerSums

open Real Finset

namespace YM.Wall3D2.Aux

/-- `sin(π m / N) = 0` iff `N ∣ m`. -/
theorem sin_pi_mul_div_eq_zero_iff (N : ℕ) (hN : 0 < N) (m : ℤ) :
    Real.sin (π * m / N) = 0 ↔ (N : ℤ) ∣ m := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : (n : ℝ) * π * N = π * m := by rw [hn]; field_simp
    have h2 : (m : ℝ) = (N : ℝ) * n := by
      have hpi := Real.pi_ne_zero
      have : π * ((n : ℝ) * N) = π * m := by linarith
      have := mul_left_cancel₀ hpi this
      linarith
    exact_mod_cast h2
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    push_cast
    field_simp

/-- telescoping form of the Dirichlet kernel -/
theorem two_sin_mul_sum_cos (c β : ℝ) (n : ℕ) :
    2 * Real.sin (β / 2) * ∑ b ∈ range n, Real.cos (c + b * β)
      = Real.sin (c + (n - 1 / 2) * β) - Real.sin (c - β / 2) := by
  induction n with
  | zero => simp; ring_nf
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have h := Real.sin_sub_sin (c + ((n : ℝ) + 1 / 2) * β) (c + ((n : ℝ) - 1 / 2) * β)
    have e1 : (c + ((n : ℝ) + 1 / 2) * β - (c + ((n : ℝ) - 1 / 2) * β)) / 2 = β / 2 := by ring
    have e2 : (c + ((n : ℝ) + 1 / 2) * β + (c + ((n : ℝ) - 1 / 2) * β)) / 2 = c + n * β := by
      ring
    rw [e1, e2] at h
    have e3 : c + (((n + 1 : ℕ) : ℝ) - 1 / 2) * β = c + ((n : ℝ) + 1 / 2) * β := by
      push_cast; ring
    rw [e3]
    linarith

/-- orthogonality of characters, real form -/
theorem sum_cos_roots (N : ℕ) (hN : 0 < N) (c : ℝ) (m : ℤ) :
    ∑ b ∈ range N, Real.cos (c + b * (2 * π * m / N))
      = if (N : ℤ) ∣ m then (N : ℝ) * Real.cos c else 0 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have h : ∀ b ∈ range N,
        Real.cos (c + b * (2 * π * ((N * q : ℤ) : ℝ) / N)) = Real.cos c := by
      intro b _
      have e : c + b * (2 * π * ((N * q : ℤ) : ℝ) / N) = c + ((b * q : ℤ) : ℝ) * (2 * π) := by
        push_cast; field_simp
      rw [e, Real.cos_add_int_mul_two_pi]
    rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]
  · have hs : Real.sin ((2 * π * m / N) / 2) ≠ 0 := by
      have e : (2 * π * (m : ℝ) / N) / 2 = π * m / N := by ring
      rw [e]
      exact fun h0 => hdiv ((sin_pi_mul_div_eq_zero_iff N hN m).1 h0)
    have h := two_sin_mul_sum_cos c (2 * π * m / N) N
    have e : c + ((N : ℝ) - 1 / 2) * (2 * π * m / N)
        = (c - (2 * π * m / N) / 2) + (m : ℝ) * (2 * π) := by
      field_simp; ring
    rw [e, Real.sin_add_int_mul_two_pi, sub_self] at h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd (by linarith) hs
    · exact h1

/-! ### Weighted geometric sums in `ℂ` -/

theorem geom_k (z : ℂ) (n : ℕ) :
    (z - 1) ^ 2 * ∑ k ∈ range n, (k : ℂ) * z ^ k = (n - 1) * z ^ (n + 1) - n * z ^ n + z := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem geom_k2 (z : ℂ) (n : ℕ) :
    (z - 1) ^ 3 * ∑ k ∈ range n, (k : ℂ) ^ 2 * z ^ k
      = (n - 1) ^ 2 * z ^ (n + 2) - (2 * n ^ 2 - 2 * n - 1) * z ^ (n + 1) + n ^ 2 * z ^ n
          - z ^ 2 - z := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- discrete Fourier transform of `B₂(k/N)` at a nontrivial `N`-th root of unity -/
theorem sum_B2_root (N : ℕ) (hN : 0 < N) (z : ℂ) (hz : z ^ N = 1) (hz1 : z ≠ 1) :
    (z - 1) ^ 2 * ∑ k ∈ range N, (((k : ℂ) / N) ^ 2 - (k : ℂ) / N + 1 / 6) * z ^ k
      = -2 * z / N := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hG : ∑ k ∈ range N, z ^ k = 0 := by
    have h := mul_geom_sum z N
    rw [hz, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left hz1'
  have hA := geom_k z N
  have hC := geom_k2 z N
  rw [show z ^ (N + 1) = z ^ N * z by ring, hz] at hA
  rw [show z ^ (N + 2) = z ^ N * z ^ 2 by ring, show z ^ (N + 1) = z ^ N * z by ring, hz] at hC
  have hsplit : ∑ k ∈ range N, (((k : ℂ) / N) ^ 2 - (k : ℂ) / N + 1 / 6) * z ^ k
      = (1 / (N : ℂ) ^ 2) * ∑ k ∈ range N, (k : ℂ) ^ 2 * z ^ k
        - (1 / (N : ℂ)) * ∑ k ∈ range N, (k : ℂ) * z ^ k
        + (1 / 6) * ∑ k ∈ range N, z ^ k := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    field_simp
  rw [hsplit, hG]
  apply mul_left_cancel₀ hz1'
  have e : (z - 1) * ((z - 1) ^ 2 * ((1 / (N : ℂ) ^ 2) * ∑ k ∈ range N, (k : ℂ) ^ 2 * z ^ k
        - (1 / (N : ℂ)) * ∑ k ∈ range N, (k : ℂ) * z ^ k + (1 / 6) * 0))
      = (1 / (N : ℂ) ^ 2) * ((z - 1) ^ 3 * ∑ k ∈ range N, (k : ℂ) ^ 2 * z ^ k)
        - (1 / (N : ℂ)) * (z - 1) * ((z - 1) ^ 2 * ∑ k ∈ range N, (k : ℂ) * z ^ k) := by
    ring
  rw [e, hA, hC]
  field_simp
  ring

/-- `(e^{iθ} - 1)² = -4 sin²(θ/2) e^{iθ}` -/
theorem exp_sub_one_sq (θ : ℝ) :
    (Complex.exp (θ * Complex.I) - 1) ^ 2
      = -4 * ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 * Complex.exp (θ * Complex.I) := by
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_sq_add_sin_sq (θ / 2)
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    nlinarith
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h2 := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h2
  have hre : (Complex.exp (θ * Complex.I))
      = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hre, hc, hs]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  have hcs : ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 = 1 - ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 := by
    have h : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_sq_add_sin_sq (θ / 2); linarith
    rw [← Complex.ofReal_pow, h]
    simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
  generalize ((Real.sin (θ / 2) : ℝ) : ℂ) = S at *
  generalize ((Real.cos (θ / 2) : ℝ) : ℂ) = K at *
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (4 * S ^ 2 * K ^ 2) * hI + (-4 * S ^ 2) * hcs

/-- finite Fourier identity for `B₂` on the grid `k/N`, with an arbitrary phase `φ`. -/
theorem sum_B2_cos (N : ℕ) (hN : 0 < N) (θ φ : ℝ) (m : ℤ) (hθ : (N : ℝ) * θ = 2 * π * m)
    (hs : Real.sin (θ / 2) ≠ 0) :
    ∑ k ∈ range N, (((k : ℝ) / N) ^ 2 - (k : ℝ) / N + 1 / 6) * Real.cos (φ + k * θ)
      = Real.cos φ / (2 * N * Real.sin (θ / 2) ^ 2) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set z : ℂ := Complex.exp (θ * Complex.I) with hzdef
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hzN : z ^ N = 1 := by
    rw [hzdef, ← Complex.exp_nat_mul]
    have e : (N : ℂ) * (θ * Complex.I) = (m : ℂ) * (2 * π * Complex.I) := by
      have h : (((N : ℝ) * θ : ℝ) : ℂ) = ((2 * π * m : ℝ) : ℂ) := by rw [hθ]
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat,
        Complex.ofReal_intCast] at h
      linear_combination Complex.I * h
    rw [e, Complex.exp_int_mul_two_pi_mul_I]
  have hsC : ((Real.sin (θ / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hsq := exp_sub_one_sq θ
  rw [← hzdef] at hsq
  have hcast : ((1 / (2 * N * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ)
      = 1 / (2 * (N : ℂ) * ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2) := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_natCast]
  generalize ((Real.sin (θ / 2) : ℝ) : ℂ) = S at hsC hsq hcast
  have hz1 : z ≠ 1 := by
    intro h1
    rw [h1] at hsq
    have h2 : S ^ 2 = 0 := by linear_combination (1 / 4 : ℂ) * hsq
    exact hsC (pow_eq_zero_iff (by norm_num) |>.1 h2)
  have hsum := sum_B2_root N hN z hzN hz1
  rw [hsq] at hsum
  have hval : ∑ k ∈ range N, (((k : ℂ) / N) ^ 2 - (k : ℂ) / N + 1 / 6) * z ^ k
      = ((1 / (2 * N * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ) := by
    rw [hcast]
    have h3 : -4 * S ^ 2 * z ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsC)) hz0
    apply mul_left_cancel₀ h3
    rw [hsum]
    field_simp
    norm_num
  have hterm : ∀ k ∈ range N,
      (((k : ℝ) / N) ^ 2 - (k : ℝ) / N + 1 / 6) * Real.cos (φ + k * θ)
      = (Complex.exp (φ * Complex.I)
          * ((((k : ℂ) / N) ^ 2 - (k : ℂ) / N + 1 / 6) * z ^ k)).re := by
    intro k _
    have e : Complex.exp (φ * Complex.I) * ((((k : ℂ) / N) ^ 2 - (k : ℂ) / N + 1 / 6) * z ^ k)
        = (((((k : ℝ) / N) ^ 2 - (k : ℝ) / N + 1 / 6 : ℝ)) : ℂ)
            * Complex.exp (((φ + k * θ : ℝ) : ℂ) * Complex.I) := by
      rw [hzdef, ← Complex.exp_nat_mul]
      push_cast
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      ring
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [sum_congr rfl hterm, ← Complex.re_sum, ← mul_sum, hval, mul_comm, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
  field_simp

/-- `∑_{p=1}^{N-1} csc²(πp/N) = (N² - 1)/3`. -/
theorem sum_inv_sin_sq (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Ico 1 N, 1 / Real.sin (π * p / N) ^ 2 = ((N : ℝ) ^ 2 - 1) / 3 := by
  have hN0 : 0 < N := by omega
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hsin : ∀ p ∈ Ico 1 N, Real.sin (π * p / N) ≠ 0 := by
    intro p hp h0
    rw [mem_Ico] at hp
    have h := (sin_pi_mul_div_eq_zero_iff N hN0 (p : ℤ)).1 (by exact_mod_cast h0)
    have := Int.le_of_dvd (by omega) h
    omega
  have h1 : ∀ p ∈ Ico 1 N, 1 / Real.sin (π * p / N) ^ 2
      = 2 * N * ∑ k ∈ range N, (((k : ℝ) / N) ^ 2 - (k : ℝ) / N + 1 / 6)
          * Real.cos (0 + p * (2 * π * (k : ℤ) / N)) := by
    intro p hp
    have hs := hsin p hp
    have h := sum_B2_cos N hN0 (2 * π * p / N) 0 (p : ℤ) (by push_cast; field_simp)
      (by rw [show (2 * π * (p : ℝ) / N) / 2 = π * p / N by ring]; exact hs)
    rw [show (2 * π * (p : ℝ) / N) / 2 = π * p / N by ring, Real.cos_zero] at h
    have h' : ∑ k ∈ range N, (((k : ℝ) / N) ^ 2 - (k : ℝ) / N + 1 / 6)
          * Real.cos (0 + p * (2 * π * (k : ℤ) / N))
        = 1 / (2 * N * Real.sin (π * p / N) ^ 2) := by
      rw [← h]
      refine sum_congr rfl fun k _ => ?_
      congr 2
      push_cast
      ring
    rw [h']
    field_simp
  rw [sum_congr rfl h1, ← mul_sum, sum_comm]
  have h2 : ∀ k ∈ range N,
      ∑ p ∈ Ico 1 N, (((k : ℝ) / N) ^ 2 - (k : ℝ) / N + 1 / 6)
          * Real.cos (0 + p * (2 * π * (k : ℤ) / N))
      = (((k : ℝ) / N) ^ 2 - (k : ℝ) / N + 1 / 6) * ((if k = 0 then (N : ℝ) else 0) - 1) := by
    intro k hk
    rw [mem_range] at hk
    rw [← mul_sum, sum_Ico_eq_sub _ (by omega : 1 ≤ N), sum_cos_roots N hN0 0 (k : ℤ)]
    congr 1
    have hdvd : ((N : ℤ) ∣ (k : ℤ)) ↔ k = 0 := by
      constructor
      · intro h
        by_contra hk0
        have := Int.le_of_dvd (by omega) h
        omega
      · rintro rfl; simp
    simp [hdvd]
  rw [sum_congr rfl h2]
  have h3 : ∀ k ∈ range N,
      (((k : ℝ) / N) ^ 2 - (k : ℝ) / N + 1 / 6) * ((if k = 0 then (N : ℝ) else 0) - 1)
      = (if k = 0 then (N : ℝ) / 6 else 0) - (((k : ℝ) / N) ^ 2 - (k : ℝ) / N + 1 / 6) := by
    intro k _
    split_ifs with h
    · subst h; simp; ring
    · ring
  rw [sum_congr rfl h3, sum_sub_distrib, sum_B2_div N hN0, sum_ite_eq' (range N) 0]
  simp only [mem_range, hN0, ite_true]
  field_simp
  ring

/-- `∏_{p=1}^{N-1} 4 sin²(πp/N) = N²` (matrix-tree / cyclotomic value at 1). -/
theorem prod_four_sin_sq (N : ℕ) (hN : 2 ≤ N) :
    ∏ p ∈ Ico 1 N, 4 * Real.sin (π * p / N) ^ 2 = (N : ℝ) ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hprim := Complex.isPrimitiveRoot_exp (n + 1) (by omega)
  have hprod := hprim.prod_one_sub_pow_eq_order
  have hterm : ∀ k ∈ range n,
      4 * Real.sin (π * ((1 + k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2
      = Complex.normSq (1 - Complex.exp (2 * π * Complex.I / ((n + 1 : ℕ) : ℂ)) ^ (k + 1)) := by
    intro k _
    have e : Complex.exp (2 * π * Complex.I / ((n + 1 : ℕ) : ℂ)) ^ (k + 1)
        = Complex.exp (((2 * π * ((1 + k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [e, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    set α : ℝ := 2 * π * ((1 + k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) with hα
    have hhalf : π * ((1 + k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = α / 2 := by rw [hα]; ring
    rw [hhalf]
    have h1 := Real.cos_sq_add_sin_sq α
    have h2 := Real.cos_sq_add_sin_sq (α / 2)
    have h3 := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h3
    nlinarith
  rw [prod_Ico_eq_prod_range, show n + 1 - 1 = n by omega, prod_congr rfl hterm, ← map_prod,
    hprod, Complex.normSq_apply]
  push_cast
  simp
  ring

end YM.Wall3D2.Aux
