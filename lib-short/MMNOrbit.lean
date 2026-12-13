import MMNFlipBase
namespace MMN.Flip
open KneserFactor
variable {n : ℕ} [NeZero n]
theorem exists_fac_period (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ∃ T : ℕ, 0 < T ∧ T ≤ 2 ^ n ∧ fac^[T] x = x := by
  let S := {z : Finset (Fin n) // z.card = x.card}
  let f : S → S := fun z => ⟨fac z.val, (card_fac _ (by simpa [z.2])).trans z.2⟩
  have hit : ∀ t, (f^[t] ⟨x, rfl⟩).val = fac^[t] x := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => simp only [Function.iterate_succ_apply', ← ih]; rfl
  have hi : f.Injective := fun z w h => Subtype.ext (fac_inj (by simpa [z.2]) (by simpa [w.2]) (congrArg Subtype.val h))
  exact ⟨_, Function.minimalPeriod_pos_of_mem_periodicPts (hi.mem_periodicPts _),
    Function.minimalPeriod_le_card.trans ((Fintype.card_le_of_injective _ Subtype.val_injective).trans (by simp)),
    by simpa only [hit] using congrArg Subtype.val (Function.iterate_minimalPeriod (f := f) (x := ⟨x, rfl⟩))⟩
end MMN.Flip
