import Mathlib

/-!
A scalar version of the nonsingularity argument for eventual glider motion.
This module proves an implication from the equations, not that actual glider
trajectories satisfy the equations. All quantities may be real numbers.
-/

namespace MMN.Flip.Motion

open Finset

/-- The homogeneous displacement equations force a zero period when the
slowest displacement is zero. The proof eliminates coordinates in increasing
speed order and does not require determinants. -/
theorem period_zero_of_stationary {m : ℕ} [NeZero m]
    (v c : Fin m → ℝ) (N T : ℝ)
    (hv : Monotone v) (hfirst : 0 < v 0)
    (hroom : 2 * ∑ j, v j < N)
    (heq : ∀ i, N * c i = v i * T +
      ∑ j, 2 * min (v i) (v j) * (c i - c j))
    (hstationary : c 0 = 0) : T = 0 := by
  have hsum0 : (∑ j, 2 * min (v 0) (v j) * (c 0 - c j)) =
      -(2 * v 0 * ∑ j, c j) := by
    simp only [hstationary, zero_sub,
      min_eq_left (hv (Fin.zero_le _)), mul_neg, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
  have hrow0 := heq 0
  rw [hsum0, hstationary, mul_zero] at hrow0
  have hT : T = 2 * ∑ j, c j := by nlinarith
  have hc : ∀ i, c i = 0 := by
      have hall : ∀ r : ℕ, ∀ i : Fin m, i.val < r → c i = 0 := by
        intro r
        induction r with
        | zero => intro i hi; omega
        | succ r ihr =>
          intro i hi
          by_cases hil : i.val < r
          · exact ihr i hil
          have hir : i.val = r := by omega
          have hweighted : (∑ j, 2 * min (v i) (v j) * c j) = v i * T := by
            rw [hT, ← mul_assoc, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hji : j < i
            · rw [ihr j (by change j.val < i.val at hji; omega)]
              ring
            · have hij : i ≤ j := le_of_not_gt hji
              rw [min_eq_left (hv hij)]
              ring
          have hbound : (∑ j, 2 * min (v i) (v j)) < N := by
            calc
              _ ≤ ∑ j, 2 * v j := Finset.sum_le_sum fun j _ => by
                linarith [min_le_right (v i) (v j)]
              _ = 2 * ∑ j, v j := (Finset.mul_sum _ _ _).symm
              _ < N := hroom
          have hrow := heq i
          simp_rw [mul_sub] at hrow
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hweighted] at hrow
          have hprod : (N - ∑ j, 2 * min (v i) (v j)) * c i = 0 := by
            nlinarith [hrow]
          exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (sub_pos.mpr hbound))
      exact fun i => hall m i i.isLt
  simp only [hc, Finset.sum_const_zero, mul_zero] at hT
  exact hT

/-- In a positive time interval, nonnegative winding counts give strictly
positive winding for the slowest glider. -/
theorem slow_winding_pos {m : ℕ} [NeZero m]
    (v c : Fin m → ℝ) (N T : ℝ)
    (hv : Monotone v) (hfirst : 0 < v 0)
    (hroom : 2 * ∑ j, v j < N) (hT : 0 < T) (hc : 0 ≤ c 0)
    (heq : ∀ i, N * c i = v i * T +
      ∑ j, 2 * min (v i) (v j) * (c i - c j)) : 0 < c 0 := by
  by_contra h
  have hz : c 0 = 0 := le_antisymm (le_of_not_gt h) hc
  have := period_zero_of_stationary v c N T hv hfirst hroom heq hz
  linarith

end MMN.Flip.Motion
