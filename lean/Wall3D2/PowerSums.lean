/-
  Wall3D2/PowerSums.lean
  Generic finite-sum lemmas used by `Wall3D2Spec.lean`:
  Faulhaber sums, the Raabe (multiplication) identities for B₂ and B₄ on the
  grid `k/N`, and the circulant re-indexing lemma for `Fin N`.
-/
module

public import Mathlib

@[expose] public section

open Finset

namespace YM.Wall3D2.Aux

theorem sum_range_id_real (n : ℕ) : ∑ k ∈ range n, (k : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_range_sq_real (n : ℕ) :
    ∑ k ∈ range n, (k : ℝ) ^ 2 = (n - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_range_cube_real (n : ℕ) :
    ∑ k ∈ range n, (k : ℝ) ^ 3 = (n * (n - 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_range_pow4_real (n : ℕ) :
    ∑ k ∈ range n, (k : ℝ) ^ 4
      = (n - 1) * n * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1) / 30 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Raabe for `B₂`: `∑_{k<N} B₂(k/N) = B₂(0)/N = 1/(6N)`. -/
theorem sum_B2_div (N : ℕ) (hN : 0 < N) :
    ∑ k ∈ range N, (((k : ℝ) / N) ^ 2 - (k : ℝ) / N + 1 / 6) = 1 / (6 * (N : ℝ)) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h : ∀ k ∈ range N, (((k : ℝ) / N) ^ 2 - (k : ℝ) / N + 1 / 6)
      = (k : ℝ) ^ 2 * (1 / (N : ℝ) ^ 2) - (k : ℝ) * (1 / N) + 1 / 6 := by
    intro k _; field_simp
  rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
    sum_range_sq_real, sum_range_id_real, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- Raabe for `B₄`: `∑_{k<N} B₄(k/N) = B₄(0)/N³ = -1/(30N³)`. -/
theorem sum_B4_div (N : ℕ) (hN : 0 < N) :
    ∑ k ∈ range N,
        (((k : ℝ) / N) ^ 4 - 2 * ((k : ℝ) / N) ^ 3 + ((k : ℝ) / N) ^ 2 - 1 / 30)
      = -1 / (30 * (N : ℝ) ^ 3) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h : ∀ k ∈ range N,
      (((k : ℝ) / N) ^ 4 - 2 * ((k : ℝ) / N) ^ 3 + ((k : ℝ) / N) ^ 2 - 1 / 30)
      = (k : ℝ) ^ 4 * (1 / (N : ℝ) ^ 4) - (k : ℝ) ^ 3 * (2 / (N : ℝ) ^ 3)
          + (k : ℝ) ^ 2 * (1 / (N : ℝ) ^ 2) - 1 / 30 := by
    intro k _; field_simp
  rw [sum_congr rfl h, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← sum_mul, ← sum_mul, sum_range_pow4_real, sum_range_cube_real, sum_range_sq_real,
    sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- A function on `ℤ` with period `N` is invariant under reduction mod `N`. -/
theorem periodic_emod (N : ℕ) (g : ℤ → ℝ) (hg : ∀ m, g (m + N) = g m) (x : ℤ) :
    g (x % N) = g x := by
  have hper : Function.Periodic g (N : ℤ) := hg
  have h := (hper.int_mul (x / N)).sub_eq x
  rw [← h, Int.emod_def]
  congr 1
  simp only [Int.cast_id]
  ring

/-- Circulant re-indexing: for an `N`-periodic `g`, the row sum `∑_j g(i - j)` over `Fin N`
    equals `∑_{k<N} g(k)`. -/
theorem sum_fin_sub_periodic (N : ℕ) (g : ℤ → ℝ) (hg : ∀ m, g (m + N) = g m) (i : Fin N) :
    ∑ j : Fin N, g ((i : ℤ) - (j : ℤ)) = ∑ k ∈ range N, g (k : ℤ) := by
  have : NeZero N := ⟨by rintro rfl; exact i.elim0⟩
  have key : ∀ j : Fin N, g ((i : ℤ) - (j : ℤ)) = g (((i - j : Fin N) : ℕ) : ℤ) := by
    intro j
    rw [Fin.val_sub, Int.natCast_mod, periodic_emod N g hg]
    have hj : (j : ℕ) ≤ N := j.isLt.le
    rw [Nat.cast_add, Nat.cast_sub hj, ← hg ((i : ℤ) - (j : ℤ))]
    congr 1
    ring
  rw [← Fin.sum_univ_eq_sum_range (fun k => g (k : ℤ)) N]
  simp_rw [key]
  exact Equiv.sum_comp (Equiv.subLeft i) (fun j : Fin N => g ((j : ℕ) : ℤ))

end YM.Wall3D2.Aux
