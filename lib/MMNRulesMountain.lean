import MMNRulesGoodCut

/-! Heights and linear counts for a single mountain. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing

@[simp] theorem bb_eq_nil (a : ℕ) : bb a = [] ↔ a = 0 := by simp [bb]

@[simp] theorem r10_bb (a : ℕ) : r10 (bb a) = bb (a - 1) := by
  induction a with
  | zero => simp [bb]
  | succ a ih =>
    rw [bb_hill (a + 1) (by omega)]
    simp only [Nat.add_sub_cancel]
    by_cases ha : a = 0
    · subst a; simp [bb]
    · rw [MMN.r10_hill (dyck_bb a) (by simpa using ha), ih]
      simpa using (bb_hill a (by omega)).symm

@[simp] theorem iterate_bb (s a : ℕ) : r10^[s] (bb a) = bb (a - s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, r10_bb]
    congr 1

@[simp] theorem height_bb (a : ℕ) : hgt (bb a) = a := by
  have he (s : ℕ) : s ≤ hgt (bb a) ↔ s ≤ a := by
    rw [← hillOn_iff _ (dyck_bb a), MMN.hillOn, iterate_bb, ne_eq, bb_eq_nil]
    omega
  exact Nat.le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

@[simp] theorem bq_bb (s a : ℕ) : MMN.bq s (bb a) = a - s := by
  rw [MMN.bq, iterate_bb]
  simp [bb, List.count_replicate]

@[simp] theorem good_var3 (v : Bool) : Good (var3 v) := by
  have hd := good_dk [true, false] (dyck_hill [] dyck_nil)
  cases v
  · simpa [var3, dk] using good_append _ _ hd good_free
  · simpa [var3, dk] using good_append _ _ good_free hd

end MMN.Rules
