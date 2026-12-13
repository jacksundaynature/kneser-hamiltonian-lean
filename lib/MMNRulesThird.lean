import MMNRulesOrderBounds

/-! A receiver distinct from the two explicitly displayed slow blocks reaches the third speed. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

@[simp] theorem SG_bb (s a : ℕ) : SG s (dk (bb a)) = if s < a then 1 else 0 := by
  simp only [SG, SQ_dk, bq_bb]
  split_ifs <;> omega

theorem vv2_pos (x : Finset (Fin n)) (hx : 2 * x.card < n) (hv : V23 x) : 0 < vv x 2 := by
  have hn := hv.1
  have he := asc_vv x hx 1 (by omega)
  have hl : 1 < (asc (Vl (MMN.word x))).length := by simp [asc, nuV] at *; omega
  have hm : (asc (Vl (MMN.word x))).getD 1 0 ∈ Vl (MMN.word x) := by
    apply (asc_mem _ _).mp
    rw [List.getD_eq_getElem _ _ hl]
    exact List.getElem_mem hl
  rw [he] at hm
  exact Vl_positive x hx _ hm

theorem height_at_least_third (x : Finset (Fin n)) (hx : 2 * x.card < n) (hv : V23 x)
    (b : ℕ) (hb : b = vv x 2) (w : List Bool) (hw : Dp w) (R : List Sym) (hR : Good R)
    (hQ : ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s (bb b) + MMN.bq s (bb 1) + SQ s R) :
    vv x 3 ≤ hgt w := by
  have hp : 0 < b := by rw [hb]; exact vv2_pos x hx hv
  have hB := good_append _ _ (good_dk _ (dyck_bb b)) (good_dk _ (dyck_bb 1))
  have hg (s : ℕ) : gap (MMN.word x) s =
      SG s (dk w) + SG s (dk (bb b)) + SG s (dk (bb 1)) + SG s R := by
    have hh := gap_add_formula x (dk w) (dk (bb b) ++ dk (bb 1) ++ R)
      (by intro s; rw [SQ_append _ _ _ hB, SQ_append _ _ _ (good_dk _ (dyck_bb b))];
          simpa only [SQ_dk, Nat.add_assoc] using hQ s) s
    rw [SG_append _ _ _ hB, SG_append _ _ _ (good_dk _ (dyck_bb b))] at hh
    simpa only [Nat.add_assoc] using hh
  by_contra hlt
  let s := vv x 3 - 1
  have hs : hgt w ≤ s := by dsimp [s]; omega
  have hsb : b ≤ s := by have := hv.2; dsimp [s]; omega
  have hs1 : 1 ≤ s := by omega
  have hwz : SG s (dk w) = 0 := by
    simp only [SG, SQ_dk, bq_zero_of_height_le w hw.1 s hs, Nat.zero_sub]
  have hwpos : 0 < SG 0 (dk w) := by simpa only [SG, SQ_dk] using bq_first_drop w hw
  have hm := SG_antitone R hR (Nat.zero_le s)
  change SG s R ≤ SG 0 R at hm
  have hg0 := hg 0
  have hgs := hg s
  simp only [SG_bb, Nat.zero_lt_one, hp, ↓reduceIte] at hg0
  simp only [hwz, SG_bb, show ¬ s < b by omega, show ¬ s < 1 by omega, ↓reduceIte] at hgs
  have ht := gap_before_third x hx hv
  change gap (MMN.word x) s + 2 = gap (MMN.word x) 0 at ht
  omega

end MMN.Rules
