/-
  Wall3D2/TrigBounds.lean
  Analytic inequalities behind the two global thresholds.

  * `sin_sq_lower_aux` : `16 s² (1/2 - s²) ≤ sin²(π s)` on `[0, 1/2]`   (SU(2) key lemma)
  * `gap_cert`         : for gaps `g₁, g₂, g₃ ≥ 0`, `g₁ + g₂ + g₃ = 1`,
        `0 ≤ (5/162) D + P + 1/405`                                  (SU(3) key lemma)
  * `gap_D_zero`       : `D = |Tr Ω|² = 0` only at the Z₃ point.

  The SU(3) proof is an analytic reduction (no box enumeration).  In the Weyl sector where
  `t = g₃` is the smallest gap, with `d = g₁ - g₂`, `C = cos(π t)`, `S = sin²(π d / 2)`:
      D                 = (2C - 1)² + 8 C S,
      P + 1/405         = -(5/162) R(t) + (t² - 1/3) d² + d⁴/6,
      R(t)              = (1 - 3t)² (5 + 30 t - 27 t²)/5,
  and the three ingredients are
      (a) `S ≥ 2 d² - d⁴`                         (the SU(2) lemma at `s = |d|/2`),
      (b) `(2C - 1)² ≥ R(t)` on `[0, 1/3]`        (`su3_line`),
      (c) `(20/81) C (2 - d²) + t² - 1/3 + d²/6 ≥ 0` for `d² ≤ (1 - 3t)²` (`su3_bracket`).
-/
import Wall3D2.TrigSums

open Real

noncomputable section

namespace YM.Wall3D2.Aux

/-- SU(2) key inequality. Equality holds only at `s = 0` and `s = 1/2`. -/
theorem sin_sq_lower_aux {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) :
    16 * s ^ 2 * (1 / 2 - s ^ 2) ≤ Real.sin (π * s) ^ 2 := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hpos := Real.pi_pos
  have hP1 : (9.8596 : ℝ) < π ^ 2 := by nlinarith
  have hP2 : π ^ 2 < 9.9225 := by nlinarith
  rcases le_total s (11 / 50) with hs | hs
  · -- piece 1: `sin x ≥ x - x³/6`
    rcases eq_or_lt_of_le h0 with rfl | hspos
    · simp
    have hx : 0 < π * s := by positivity
    have hsin := Real.sin_gt_sub_cube hx
    have hs2 : s ^ 2 ≤ (11 / 50) ^ 2 := pow_le_pow_left₀ h0 hs 2
    have hlow : 0 ≤ π * s - (π * s) ^ 3 / 6 := by
      have e : π * s - (π * s) ^ 3 / 6 = π * s * (1 - π ^ 2 * s ^ 2 / 6) := by ring
      rw [e]
      apply mul_nonneg hx.le
      nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 hP2.le)]
    have hsq : (π * s - (π * s) ^ 3 / 6) ^ 2 ≤ Real.sin (π * s) ^ 2 :=
      pow_le_pow_left₀ hlow hsin.le 2
    refine le_trans ?_ hsq
    have e : (π * s - (π * s) ^ 3 / 6) ^ 2 = s ^ 2 * (π ^ 2 * (1 - π ^ 2 * s ^ 2 / 6) ^ 2) := by
      ring
    rw [e]
    have key : 8 - 16 * s ^ 2 ≤ π ^ 2 * (1 - π ^ 2 * s ^ 2 / 6) ^ 2 := by
      have e2 : π ^ 2 * (1 - π ^ 2 * s ^ 2 / 6) ^ 2
          = π ^ 2 - (π ^ 2) ^ 2 * s ^ 2 / 3 + (π ^ 2) ^ 3 * s ^ 4 / 36 := by ring
      have hPP : (π ^ 2) ^ 2 ≤ 99 := by nlinarith
      have hP3 : 0 ≤ (π ^ 2) ^ 3 * s ^ 4 / 36 := by positivity
      have h3 := mul_nonneg (sq_nonneg s) (sub_nonneg.2 hPP)
      rw [e2]
      nlinarith
    calc 16 * s ^ 2 * (1 / 2 - s ^ 2) = s ^ 2 * (8 - 16 * s ^ 2) := by ring
      _ ≤ s ^ 2 * (π ^ 2 * (1 - π ^ 2 * s ^ 2 / 6) ^ 2) :=
        mul_le_mul_of_nonneg_left key (sq_nonneg s)
  · -- piece 2: `cos y ≥ 1 - y²/2` around the centre element `s = 1/2`
    obtain ⟨r, hr⟩ : ∃ r, r = 1 / 2 - s := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by rw [hr]; linarith
    have hr1 : r ≤ 7 / 25 := by rw [hr]; linarith
    have hs' : s = 1 / 2 - r := by rw [hr]; ring
    have hcos : Real.sin (π * s) = Real.cos (π * r) := by
      rw [hr, show π * (1 / 2 - s) = π / 2 - π * s by ring, Real.cos_pi_div_two_sub]
    have hlow := Real.one_sub_sq_div_two_le_cos (x := π * r)
    have hr2 : r ^ 2 ≤ (7 / 25) ^ 2 := pow_le_pow_left₀ hr0 hr1 2
    have hnn : 0 ≤ 1 - (π * r) ^ 2 / 2 := by
      have e : (π * r) ^ 2 = π ^ 2 * r ^ 2 := by ring
      rw [e]
      nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.2 hP2.le)]
    rw [hcos]
    have hsq : (1 - (π * r) ^ 2 / 2) ^ 2 ≤ Real.cos (π * r) ^ 2 := pow_le_pow_left₀ hnn hlow 2
    refine le_trans ?_ hsq
    rw [hs']
    have key : 0 ≤ (16 - π ^ 2) - 32 * r + (16 + (π ^ 2) ^ 2 / 4) * r ^ 2 := by
      have hPP : (97 : ℝ) ≤ (π ^ 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (r - 7 / 25), mul_nonneg (sq_nonneg r) (sub_nonneg.2 hPP)]
    have e : (1 - (π * r) ^ 2 / 2) ^ 2 - 16 * (1 / 2 - r) ^ 2 * (1 / 2 - (1 / 2 - r) ^ 2)
        = r ^ 2 * ((16 - π ^ 2) - 32 * r + (16 + (π ^ 2) ^ 2 / 4) * r ^ 2) := by ring
    have h3 := mul_nonneg (sq_nonneg r) key
    linarith

/-- chord bound from concavity of `cos` on `[0, π/3]` -/
theorem cos_chord_third {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 3) :
    1 - 3 / 2 * t ≤ Real.cos (π * t) := by
  have hconc := strictConcaveOn_cos_Icc.concaveOn
  have hpos := Real.pi_pos
  have hx : (0 : ℝ) ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have hy : π / 3 ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have h := hconc.2 hx hy (by linarith : (0 : ℝ) ≤ 1 - 3 * t) (by linarith : (0 : ℝ) ≤ 3 * t) (by ring)
  simp only [smul_eq_mul, Real.cos_zero, Real.cos_pi_div_three] at h
  have e : (1 - 3 * t) * 0 + 3 * t * (π / 3) = π * t := by ring
  rw [e] at h
  linarith

/-- chord bound from concavity of `cos` on `[π/4, π/3]` -/
theorem cos_chord_quarter_third {t : ℝ} (h0 : 1 / 4 ≤ t) (h1 : t ≤ 1 / 3) :
    1 / 2 + 62 / 25 * (1 / 3 - t) ≤ Real.cos (π * t) := by
  have hconc := strictConcaveOn_cos_Icc.concaveOn
  have hpos := Real.pi_pos
  have hx : π / 4 ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have hy : π / 3 ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have h := hconc.2 hx hy (by linarith : (0 : ℝ) ≤ 4 - 12 * t)
    (by linarith : (0 : ℝ) ≤ 12 * t - 3) (by ring)
  simp only [smul_eq_mul, Real.cos_pi_div_four, Real.cos_pi_div_three] at h
  have e : (4 - 12 * t) * (π / 4) + (12 * t - 3) * (π / 3) = π * t := by ring
  rw [e] at h
  have h2 : (1.4134 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - 12 * t) (by linarith : (0 : ℝ) ≤ √2 - 1.4134)]

/-- SU(3), symmetric line `g = (σ/2, σ/2, t)`: `|Tr Ω|² = (2 cos πt - 1)²` dominates `R(t)`.
    Double zeros at `t = 0` (split holonomy) and `t = 1/3` (Z₃ point). -/
theorem su3_line {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 3) :
    (1 - 3 * t) ^ 2 * (5 + 30 * t - 27 * t ^ 2) / 5 ≤ (2 * Real.cos (π * t) - 1) ^ 2 := by
  rcases le_total t (1 / 4) with ht | ht
  · have hpi2 := Real.pi_lt_d2
    have hpos := Real.pi_pos
    have hP2 : π ^ 2 < 9.9225 := by nlinarith
    have hlow := Real.one_sub_sq_div_two_le_cos (x := π * t)
    have ht2 : t ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ h0 ht 2
    have hb : 0 ≤ 1 - 3969 / 400 * t ^ 2 := by nlinarith
    have hC : 1 - 3969 / 400 * t ^ 2 ≤ 2 * Real.cos (π * t) - 1 := by
      have e : (π * t) ^ 2 = π ^ 2 * t ^ 2 := by ring
      rw [e] at hlow
      nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 hP2.le)]
    have hsq := pow_le_pow_left₀ hb hC 2
    refine le_trans ?_ hsq
    have key : 0 ≤ (162 / 5 - 2 * (3969 / 400)) - 432 / 5 * t
        + ((3969 / 400) ^ 2 + 243 / 5) * t ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 4 - t)
        (by linarith : (0 : ℝ) ≤ 432 / 5 - ((3969 / 400) ^ 2 + 243 / 5) * (t + 1 / 4))]
    have e : (1 - 3969 / 400 * t ^ 2) ^ 2 - (1 - 3 * t) ^ 2 * (5 + 30 * t - 27 * t ^ 2) / 5
        = t ^ 2 * ((162 / 5 - 2 * (3969 / 400)) - 432 / 5 * t
            + ((3969 / 400) ^ 2 + 243 / 5) * t ^ 2) := by ring
    have h3 := mul_nonneg (sq_nonneg t) key
    linarith
  · have hch := cos_chord_quarter_third ht h1
    have hb : 0 ≤ 124 / 75 * (1 - 3 * t) := by nlinarith
    have hC : 124 / 75 * (1 - 3 * t) ≤ 2 * Real.cos (π * t) - 1 := by linarith
    have hsq := pow_le_pow_left₀ hb hC 2
    refine le_trans ?_ hsq
    have ht2 : (1 / 4 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht 2
    have hq : (5 + 30 * t - 27 * t ^ 2) / 5 ≤ (124 / 75) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left hq (sq_nonneg (1 - 3 * t))
    have e : (124 / 75 * (1 - 3 * t)) ^ 2 = (1 - 3 * t) ^ 2 * (124 / 75) ^ 2 := by ring
    rw [e]
    calc (1 - 3 * t) ^ 2 * (5 + 30 * t - 27 * t ^ 2) / 5
        = (1 - 3 * t) ^ 2 * ((5 + 30 * t - 27 * t ^ 2) / 5) := by ring
      _ ≤ _ := h3

/-- SU(3), transverse direction: the coefficient of `d²` stays non-negative in the sector. -/
theorem su3_bracket {t D C : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 3) (hD0 : 0 ≤ D)
    (hD : D ≤ (1 - 3 * t) ^ 2) (hC : 1 - 3 / 2 * t ≤ C) :
    0 ≤ 20 / 81 * C * (2 - D) + t ^ 2 - 1 / 3 + D / 6 := by
  have hD1 : D ≤ 1 := by nlinarith
  have h2 : 20 / 81 * (1 - 3 / 2 * t) * (2 - D) ≤ 20 / 81 * C * (2 - D) := by
    have := mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ 2 - D)
    nlinarith
  suffices h : 0 ≤ 20 / 81 * (1 - 3 / 2 * t) * (2 - D) + t ^ 2 - 1 / 3 + D / 6 by linarith
  have e : 20 / 81 * (1 - 3 / 2 * t) * (2 - D) + t ^ 2 - 1 / 3 + D / 6
      = (13 / 81 - 60 / 81 * t + t ^ 2) + D * (10 / 27 * t - 13 / 162) := by ring
  rw [e]
  have hG0 : 0 < 13 / 81 - 60 / 81 * t + t ^ 2 := by nlinarith [sq_nonneg (t - 30 / 81)]
  rcases le_total (13 / 60) t with ht | ht
  · have : 0 ≤ D * (10 / 27 * t - 13 / 162) := mul_nonneg hD0 (by linarith)
    linarith
  · have hneg : 10 / 27 * t - 13 / 162 ≤ 0 := by linarith
    have h3 : (1 - 3 * t) ^ 2 * (10 / 27 * t - 13 / 162) ≤ D * (10 / 27 * t - 13 / 162) :=
      mul_le_mul_of_nonpos_right hD hneg
    have h4 : 0 ≤ (13 / 81 - 60 / 81 * t + t ^ 2)
        + (1 - 3 * t) ^ 2 * (10 / 27 * t - 13 / 162) := by
      have e2 : (13 / 81 - 60 / 81 * t + t ^ 2) + (1 - 3 * t) ^ 2 * (10 / 27 * t - 13 / 162)
          = 13 / 162 + 1 / 9 * t - 35 / 18 * t ^ 2 + 10 / 3 * t ^ 3 := by ring
      rw [e2]
      have ht3 : 0 ≤ t ^ 3 := by positivity
      nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 13 / 60 - t)]
    linarith

/-! ### SU(3) in gap coordinates -/

/-- `B₄(x) = x⁴ - 2x³ + x² - 1/30` -/
def b4 (x : ℝ) : ℝ := x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30

/-- `|Tr Ω|²` for SU(3) in terms of the three eigenvalue gaps -/
def Dgap (g1 g2 g3 : ℝ) : ℝ :=
  3 + 2 * (Real.cos (2 * π * g1) + Real.cos (2 * π * g2) + Real.cos (2 * π * g3))

/-- `P = L⁴ V_GPY/π²` for SU(3) in terms of the three eigenvalue gaps -/
def Pgap (g1 g2 g3 : ℝ) : ℝ := 2 / 3 * (3 * b4 0 + 2 * (b4 g1 + b4 g2 + b4 g3))

theorem Dgap_decomp {g1 g2 t : ℝ} (hsum : g1 + g2 + t = 1) :
    Dgap g1 g2 t = (2 * Real.cos (π * t) - 1) ^ 2
      + 8 * Real.cos (π * t) * Real.sin (π * (g1 - g2) / 2) ^ 2 := by
  unfold Dgap
  have h1 := Real.cos_add_cos (2 * π * g1) (2 * π * g2)
  have e1 : (2 * π * g1 + 2 * π * g2) / 2 = π - π * t := by
    have : g1 + g2 = 1 - t := by linarith
    calc (2 * π * g1 + 2 * π * g2) / 2 = π * (g1 + g2) := by ring
      _ = π - π * t := by rw [this]; ring
  have e2 : (2 * π * g1 - 2 * π * g2) / 2 = 2 * (π * (g1 - g2) / 2) := by ring
  rw [e1, e2, Real.cos_pi_sub, Real.cos_two_mul] at h1
  have h2 := Real.cos_two_mul (π * t)
  rw [show 2 * (π * t) = 2 * π * t by ring] at h2
  have h3 := Real.cos_sq_add_sin_sq (π * (g1 - g2) / 2)
  rw [h1, h2]
  have h4 : Real.cos (π * (g1 - g2) / 2) ^ 2 = 1 - Real.sin (π * (g1 - g2) / 2) ^ 2 := by
    linarith
  rw [h4]
  ring

theorem Pgap_decomp {g1 g2 t : ℝ} (hsum : g1 + g2 + t = 1) :
    Pgap g1 g2 t + 1 / 405 = -(5 / 162) * ((1 - 3 * t) ^ 2 * (5 + 30 * t - 27 * t ^ 2) / 5)
      + (t ^ 2 - 1 / 3) * (g1 - g2) ^ 2 + (g1 - g2) ^ 4 / 6 := by
  have hg1 : g1 = 1 - t - g2 := by linarith
  subst hg1
  unfold Pgap b4
  ring

/-- facts shared by the three sector statements -/
theorem sector_facts {g1 g2 t : ℝ} (ht0 : 0 ≤ t) (h1 : t ≤ g1) (h2 : t ≤ g2)
    (hsum : g1 + g2 + t = 1) :
    t ≤ 1 / 3 ∧ (g1 - g2) ^ 2 ≤ (1 - 3 * t) ^ 2 ∧ 1 / 2 ≤ Real.cos (π * t)
      ∧ 2 * (g1 - g2) ^ 2 - (g1 - g2) ^ 4 ≤ Real.sin (π * (g1 - g2) / 2) ^ 2 := by
  have ht1 : t ≤ 1 / 3 := by linarith
  have hd : |g1 - g2| ≤ 1 - 3 * t := by rw [abs_le]; constructor <;> linarith
  have hd2 : (g1 - g2) ^ 2 ≤ (1 - 3 * t) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (g1 - g2)) hd 2
    rwa [sq_abs] at this
  have hC := cos_chord_third ht0 ht1
  refine ⟨ht1, hd2, by linarith, ?_⟩
  have hs := sin_sq_lower_aux (s := |g1 - g2| / 2) (by positivity) (by linarith)
  have e : Real.sin (π * (|g1 - g2| / 2)) ^ 2 = Real.sin (π * (g1 - g2) / 2) ^ 2 := by
    rcases abs_cases (g1 - g2) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; congr 2; ring
    · rw [h, show π * (-(g1 - g2) / 2) = -(π * (g1 - g2) / 2) by ring, Real.sin_neg, neg_sq]
  rw [e] at hs
  have e2 : 16 * (|g1 - g2| / 2) ^ 2 * (1 / 2 - (|g1 - g2| / 2) ^ 2)
      = 2 * (g1 - g2) ^ 2 - (g1 - g2) ^ 4 := by
    have h4 : |g1 - g2| ^ 4 = (g1 - g2) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    have h2' : |g1 - g2| ^ 2 = (g1 - g2) ^ 2 := sq_abs _
    calc 16 * (|g1 - g2| / 2) ^ 2 * (1 / 2 - (|g1 - g2| / 2) ^ 2)
        = 2 * |g1 - g2| ^ 2 - |g1 - g2| ^ 4 := by ring
      _ = _ := by rw [h2', h4]
  rw [e2] at hs
  exact hs

theorem sector_D_nonneg {g1 g2 t : ℝ} (ht0 : 0 ≤ t) (h1 : t ≤ g1) (h2 : t ≤ g2)
    (hsum : g1 + g2 + t = 1) : 0 ≤ Dgap g1 g2 t := by
  obtain ⟨_, _, hC, _⟩ := sector_facts ht0 h1 h2 hsum
  rw [Dgap_decomp hsum]
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ 8 * Real.cos (π * t))
    (sq_nonneg (Real.sin (π * (g1 - g2) / 2)))
  nlinarith [sq_nonneg (2 * Real.cos (π * t) - 1)]

theorem sector_D_zero {g1 g2 t : ℝ} (ht0 : 0 ≤ t) (h1 : t ≤ g1) (h2 : t ≤ g2)
    (hsum : g1 + g2 + t = 1) (hD : Dgap g1 g2 t = 0) : t = 1 / 3 := by
  obtain ⟨ht1, _, hC, _⟩ := sector_facts ht0 h1 h2 hsum
  rw [Dgap_decomp hsum] at hD
  have hnn := mul_nonneg (by linarith : (0 : ℝ) ≤ 8 * Real.cos (π * t))
    (sq_nonneg (Real.sin (π * (g1 - g2) / 2)))
  have hsq : (2 * Real.cos (π * t) - 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * Real.cos (π * t) - 1)]
  have hcos : Real.cos (π * t) = Real.cos (π / 3) := by
    rw [Real.cos_pi_div_three]
    have := pow_eq_zero_iff (two_ne_zero) |>.1 hsq
    linarith
  have hpos := Real.pi_pos
  have hm1 : π * t ∈ Set.Icc 0 π := ⟨by positivity, by nlinarith⟩
  have hm2 : π / 3 ∈ Set.Icc 0 π := ⟨by positivity, by linarith⟩
  have hinj := Real.injOn_cos hm1 hm2 hcos
  have : π * t = π * (1 / 3) := by rw [hinj]; ring
  exact mul_left_cancel₀ hpos.ne' this

theorem sector_cert {g1 g2 t : ℝ} (ht0 : 0 ≤ t) (h1 : t ≤ g1) (h2 : t ≤ g2)
    (hsum : g1 + g2 + t = 1) : 0 ≤ 5 / 162 * Dgap g1 g2 t + Pgap g1 g2 t + 1 / 405 := by
  obtain ⟨ht1, hd2, hC, hS⟩ := sector_facts ht0 h1 h2 hsum
  have hline := su3_line ht0 ht1
  have hCh := cos_chord_third ht0 ht1
  have hbr := su3_bracket ht0 ht1 (sq_nonneg (g1 - g2)) hd2 hCh
  have hP := Pgap_decomp hsum
  rw [add_assoc, hP, Dgap_decomp hsum]
  have hC0 : 0 ≤ Real.cos (π * t) := by linarith
  have hS' := mul_le_mul_of_nonneg_left hS hC0
  have hbr' := mul_nonneg (sq_nonneg (g1 - g2)) hbr
  have e : (g1 - g2) ^ 4 = ((g1 - g2) ^ 2) ^ 2 := by ring
  nlinarith

private theorem min_cases (g1 g2 g3 : ℝ) :
    (g3 ≤ g1 ∧ g3 ≤ g2) ∨ (g1 ≤ g2 ∧ g1 ≤ g3) ∨ (g2 ≤ g1 ∧ g2 ≤ g3) := by
  rcases le_total g1 g2 with h | h <;> rcases le_total g1 g3 with h' | h' <;>
    rcases le_total g2 g3 with h'' | h'' <;>
    first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem Dgap_rot (g1 g2 g3 : ℝ) : Dgap g2 g3 g1 = Dgap g1 g2 g3 := by unfold Dgap; ring
theorem Dgap_swap (g1 g2 g3 : ℝ) : Dgap g1 g3 g2 = Dgap g1 g2 g3 := by unfold Dgap; ring
theorem Pgap_rot (g1 g2 g3 : ℝ) : Pgap g2 g3 g1 = Pgap g1 g2 g3 := by unfold Pgap; ring
theorem Pgap_swap (g1 g2 g3 : ℝ) : Pgap g1 g3 g2 = Pgap g1 g2 g3 := by unfold Pgap; ring

/-- `|Tr Ω|² ≥ 0` (gap form). -/
theorem gap_D_nonneg {g1 g2 g3 : ℝ} (h1 : 0 ≤ g1) (h2 : 0 ≤ g2) (h3 : 0 ≤ g3)
    (hsum : g1 + g2 + g3 = 1) : 0 ≤ Dgap g1 g2 g3 := by
  rcases min_cases g1 g2 g3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact sector_D_nonneg h3 ha hb hsum
  · rw [← Dgap_rot]; exact sector_D_nonneg h1 ha hb (by linarith)
  · rw [← Dgap_swap]; exact sector_D_nonneg h2 ha hb (by linarith)

/-- `|Tr Ω|² = 0` on the alcove only at the Z₃ point (gap form). -/
theorem gap_D_zero {g1 g2 g3 : ℝ} (h1 : 0 ≤ g1) (h2 : 0 ≤ g2) (h3 : 0 ≤ g3)
    (hsum : g1 + g2 + g3 = 1) (hD : Dgap g1 g2 g3 = 0) :
    g1 = 1 / 3 ∧ g2 = 1 / 3 ∧ g3 = 1 / 3 := by
  rcases min_cases g1 g2 g3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have := sector_D_zero h3 ha hb hsum hD
    refine ⟨by linarith, by linarith, this⟩
  · have := sector_D_zero h1 ha hb (by linarith) (by rw [Dgap_rot]; exact hD)
    refine ⟨this, by linarith, by linarith⟩
  · have := sector_D_zero h2 ha hb (by linarith) (by rw [Dgap_swap]; exact hD)
    refine ⟨by linarith, this, by linarith⟩

/-- SU(3) global certificate at `η* = 5/162` (gap form). -/
theorem gap_cert {g1 g2 g3 : ℝ} (h1 : 0 ≤ g1) (h2 : 0 ≤ g2) (h3 : 0 ≤ g3)
    (hsum : g1 + g2 + g3 = 1) : 0 ≤ 5 / 162 * Dgap g1 g2 g3 + Pgap g1 g2 g3 + 1 / 405 := by
  rcases min_cases g1 g2 g3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact sector_cert h3 ha hb hsum
  · rw [← Dgap_rot, ← Pgap_rot]; exact sector_cert h1 ha hb (by linarith)
  · rw [← Dgap_swap, ← Pgap_swap]; exact sector_cert h2 ha hb (by linarith)

end YM.Wall3D2.Aux
