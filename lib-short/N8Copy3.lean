import N8Copy2
namespace MMN.N8Copy
open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem cast_succ_add (s : Fin n) (j : ℕ) : s + ((j+1 : ℕ) : Fin n) = s + (j : Fin n) + 1 := by
  push_cast; ring
theorem hY_step (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (j : ℕ) :
    ((hY y (s + ((j+1 : ℕ) : Fin n)) : ℕ) : ℤ) =
      max 0 ((hY y (s + (j : Fin n)) : ℤ) + sgn y (s + (j : Fin n))) := by
  rw [cast_succ_add, hY_succ y hy]
  unfold sgn
  split_ifs <;> omega
theorem hY_ge_walk (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) :
    ∀ j : ℕ, (hY y s : ℤ) + wsum y s j ≤ hY y (s + (j : Fin n))
  | 0 => by simp [wsum_zero]
  | j+1 => by
    have := hY_ge_walk y hy s j
    rw [hY_step y hy, wsum_succ]
    omega
theorem hY_exact (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) :
    ∀ j : ℕ, (∀ i : ℕ, i ≤ j → 0 ≤ (hY y s : ℤ) + wsum y s i) →
      (hY y (s + (j : Fin n)) : ℤ) = hY y s + wsum y s j
  | 0, _ => by simp [wsum_zero]
  | j+1, h => by
    have ih := hY_exact y hy s j (fun i hi => h i (by omega))
    have hj := h (j+1) le_rfl
    rw [hY_step y hy, ih]
    rw [wsum_succ] at hj ⊢
    omega
theorem hY_exact_pos (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) :
    ∀ j : ℕ, (∀ i : ℕ, i < j → 0 < hY y (s + (i : Fin n))) →
      (hY y (s + (j : Fin n)) : ℤ) = hY y s + wsum y s j
  | 0, _ => by simp [wsum_zero]
  | j+1, h => by
    have ih := hY_exact_pos y hy s j (fun i hi => h i (by omega))
    have hj := h j (by omega)
    rw [hY_step y hy, wsum_succ]
    have := sgn_cases y (s + (j : Fin n))
    omega
theorem hY_le_walk (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) :
    ∀ j : ℕ, (hY y (s + (j : Fin n)) : ℤ) ≤ hY y s + wsum y s j ∨
      ∃ i : ℕ, i ≤ j ∧ (hY y (s + (j : Fin n)) : ℤ) ≤ wsum y s j - wsum y s i
  | 0 => by simp [wsum_zero]
  | j+1 => by
    rw [hY_step y hy, wsum_succ]
    rcases hY_le_walk y hy s j with h | ⟨i, hi, h⟩ <;>
      by_cases hc : (hY y (s + (j : Fin n)) : ℤ) + sgn y (s + (j : Fin n)) ≤ 0
    · exact .inr ⟨j+1, le_rfl, by rw [wsum_succ]; omega⟩
    · exact .inl (by omega)
    · exact .inr ⟨j+1, le_rfl, by rw [wsum_succ]; omega⟩
    · exact .inr ⟨i, by omega, by omega⟩
theorem hY_zero_of_min (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (h0 : hY y s = 0)
    (j : ℕ) (hmin : ∀ i : ℕ, i ≤ j → wsum y s j ≤ wsum y s i) : hY y (s + (j : Fin n)) = 0 := by
  have := hmin 0 (by omega)
  rw [wsum_zero] at this
  rcases hY_le_walk y hy s j with h | ⟨i, hi, h⟩
  · omega
  · have := hmin i hi; omega
theorem hY_zero_exists (y : Finset (Fin n)) (hy : 2 * y.card < n) : ∃ c, hY y c = 0 := by
  obtain ⟨c, hc, hcf⟩ := MMN.exists_unmatched y hy
  exact ⟨c, by by_contra hne; exact hcf ((mem_fac_iff_hY_pos y hy c hc).mpr (by omega))⟩
theorem fin_sub_add (s : Fin n) (a b : ℕ) (hab : b ≤ a) :
    s - (a : Fin n) + (b : Fin n) = s - ((a - b : ℕ) : Fin n) := by
  rw [Nat.cast_sub hab]; ring
end MMN.N8Copy
