import MMNFlipBase

/-! Finite-orbit facts for the fixed factor map, without a glider hypothesis. -/

namespace MMN.Flip

open KneserFactor

variable {n : ℕ} [NeZero n]

/-- Every valid configuration lies on a cycle, with a crude explicit period bound. -/
theorem exists_fac_period (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ∃ T : ℕ, 0 < T ∧ T ≤ 2 ^ n ∧ fac^[T] x = x := by
  classical
  let S := {z : Finset (Fin n) // z.card = x.card}
  let f : S → S := fun z => ⟨fac z.val,
    (card_fac _ (by rw [z.property]; exact hx)).trans z.property⟩
  let y : S := ⟨x, rfl⟩
  have hi : Function.Injective f := by
    intro z w h
    apply Subtype.ext
    exact fac_inj (by rw [z.property]; exact hx) (by rw [w.property]; exact hx)
      (congrArg Subtype.val h)
  have hit : ∀ t, (f^[t] y).val = fac^[t] x := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [Function.iterate_succ_apply']
      change fac ((f^[t] y).val) = fac (fac^[t] x)
      rw [ih]
  have hp := hi.mem_periodicPts y
  let T := Function.minimalPeriod f y
  refine ⟨T, Function.minimalPeriod_pos_of_mem_periodicPts hp, ?_, ?_⟩
  · calc
      T ≤ Fintype.card S := Function.minimalPeriod_le_card
      _ ≤ Fintype.card (Finset (Fin n)) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = 2 ^ n := by simp
  · have he := congrArg Subtype.val (Function.iterate_minimalPeriod (f := f) (x := y))
    simpa only [hit] using he

/-- The unbounded existential in T8 can be restricted to an explicit finite search. -/
theorem chiPat_bounded_iff (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (a : ℕ) (p : Fin n) :
    (∃ t, chiPat p a (fac^[t] x)) ↔ ∃ t < 2 ^ n, chiPat p a (fac^[t] x) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨T, hT, hbound, hperiod⟩ := exists_fac_period x hx
    have hp : Function.IsPeriodicPt fac T x := hperiod
    refine ⟨t % T, (Nat.mod_lt t hT).trans_le hbound, ?_⟩
    rwa [hp.iterate_mod_apply]
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

end MMN.Flip
