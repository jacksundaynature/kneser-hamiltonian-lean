import MMNOrbit
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem adjacent_ten (x : Finset (Fin n)) (p : Fin n)
    (hp : p ∈ x) (hq : p + 1 ∉ x) : p + 1 ∈ fac x := Finset.mem_image.mpr ⟨p, hp, by
  simp [mate, ret_eq_of x p 2 (by omega) (by rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, wsum_succ, wsum_succ, wsum_zero]; simp [sgn, hp, hq]) fun t ht ht2 => by
    obtain rfl : t = 1 := by omega
    simp [wsum_one x p hp]]⟩
theorem always_covered_successor (P : ℕ → Fin n → Prop) (T : ℕ) (hT : 0 < T)
    (hperiod : ∀ t p, P (t + T) p ↔ P t p)
    (hdis : ∀ t p, P t p → ¬ P (t + 1) p)
    (hten : ∀ t p, P t p → ¬ P t (p + 1) → P (t + 1) (p + 1))
    (p : Fin n) (hp : ∀ t, P t p ∨ P (t + 1) p) :
    ∀ t, P t (p + 1) ∨ P (t + 1) (p + 1) := by
  intro t
  by_contra! h
  have hall : ∀ m, P (t + 1 + 2 * m) p ∧ ¬ P (t + 1 + 2 * m) (p + 1) := by
    intro m
    induction m with
    | zero => exact ⟨(hp t).resolve_left fun ht => h.2 (hten t p ht h.1), h.2⟩
    | succ m ih => grind
  have := hten _ p (hall (T - 1)).1 (hall (T - 1)).2
  rw [show t + 1 + 2 * (T - 1) + 1 = t + T + T by omega, hperiod, hperiod] at this
  grind
theorem exists_unmatched_iterate (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (p : Fin n) : ∃ t, p ∉ fac^[t] x ∧ p ∉ fac (fac^[t] x) := by
  obtain ⟨T, hT, _, hcycle⟩ := exists_fac_period x hx
  by_contra! h
  have hall : ∀ (m t : ℕ), p + (m : Fin n) ∈ fac^[t] x ∨ p + (m : Fin n) ∈ fac^[t+1] x := by
    intro m
    induction m with
    | zero => intro t; rw [Function.iterate_succ_apply']; simp; tauto
    | succ m ih =>
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        always_covered_successor (fun t q => q ∈ fac^[t] x) T hT
          (fun t q => by simp only [Function.iterate_add_apply, hcycle])
          (fun t q hq h => Finset.disjoint_left.mp (disjoint_fac _ (by rw [card_iterate_fac x hx]; exact hx)) hq
            (by simpa only [Function.iterate_succ_apply'] using h))
          (fun t q hq hn => by simpa only [Function.iterate_succ_apply'] using adjacent_ten _ q hq hn) _ ih
  obtain ⟨q, hq, hqf⟩ := MMN.exists_unmatched x hx
  simpa [hq, hqf] using hall (q - p).val 0
theorem exists_unmatched_iterate_after (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (p : Fin n) (s : ℕ) : ∃ t, s ≤ t ∧ p ∉ fac^[t] x ∧ p ∉ fac (fac^[t] x) := let ⟨t, ht, htf⟩ := exists_unmatched_iterate (fac^[s] x) (by rwa [card_iterate_fac x hx]) p
⟨t + s, by omega, by rwa [Function.iterate_add_apply], by rwa [Function.iterate_add_apply]⟩
end MMN.Flip
