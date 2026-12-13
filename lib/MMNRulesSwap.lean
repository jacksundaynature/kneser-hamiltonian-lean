import MMNRulesPart24

/-! The common local count change for rules 3, 5, 6 and 7. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

attribute [local simp] good_append good_dk dyck_bb dyck_hill

/-- Remove a hill and add a hill around a later block. A balanced intervening string is allowed. -/
theorem Q_swap_hills (x y : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ)
    (A d B w : List Bool) (C t : List Sym)
    (hA : IsDyck A) (hd : IsDyck d) (hB : IsDyck B) (hw : IsDyck w) (hC : Good C)
    (hs : (sym x).rotate r = dk A ++ dk (true :: (d ++ [false])) ++ dk B ++ C ++ [.free] ++
      dk w ++ [.free] ++ t)
    (hi : (sym y).rotate r = dk A ++ [.free] ++ dk d ++ [.free] ++ dk B ++ C ++
      dk (true :: (w ++ [false])) ++ t) :
    ∀ s, Q s (MMN.word y) + (if s ≤ hgt d then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt w then 1 else 0) := by
  have ht : Good t := by
    apply good_tail x hx r
      (dk A ++ dk (true :: (d ++ [false])) ++ dk B ++ C ++ [.free] ++ dk w) t
    · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)) hC) good_free) (good_dk _ hw))
    · simpa only [List.append_assoc, List.singleton_append] using hs
  have hgs : Good (dk A ++ dk (true :: (d ++ [false])) ++ dk B ++ C ++ [.free] ++
      dk w ++ [.free] ++ t) := by exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)) hC) good_free) (good_dk _ hw)) good_free) ht)
  have hgi : Good (dk A ++ [.free] ++ dk d ++ [.free] ++ dk B ++ C ++
      dk (true :: (w ++ [false])) ++ t) := by exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) good_free) (good_dk _ hd)) good_free) (good_dk _ hB)) hC) (good_dk _ (dyck_hill _ hw))) ht)
  intro s
  rw [Q_of_symbols y r _ hi hgi (by simp) s, Q_of_symbols x r _ hs hgs (by simp) s]
  simp only [SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)) hC) good_free) (good_dk _ hw)) good_free),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)) hC) good_free) (good_dk _ hw)),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)) hC) good_free),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)) hC),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)),
    SQ_append s _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))),
    SQ_append s _ _ (good_dk _ hA),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) good_free) (good_dk _ hd)) good_free) (good_dk _ hB)) hC) (good_dk _ (dyck_hill _ hw))),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) good_free) (good_dk _ hd)) good_free) (good_dk _ hB)) hC),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) good_free) (good_dk _ hd)) good_free) (good_dk _ hB)),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) good_free) (good_dk _ hd)) good_free),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) good_free) (good_dk _ hd)),
    SQ_append s _ _ (good_append _ _ (good_dk _ hA) good_free),
    SQ_append s _ _ (good_dk _ hA), SQ_dk, SQ_free_cons, SQ_nil]
  rw [MMN.bq_hill hd s, MMN.bq_hill hw s]
  simp only [hillOn_iff d hd s, hillOn_iff w hw s]
  omega

theorem Q_rule3 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat3 p x r a c w t)
    (hy : (sym y).rotate r = img3 a c w t) :
    ∀ s, Q s (MMN.word y) + (if s ≤ a - 1 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt w then 1 else 0) := by
  obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx
  have hQ := Q_swap_hills x y (by omega) r [] (bb (a - 1)) [] w (F c) t
    dyck_nil (dyck_bb _) dyck_nil hw.1 (good_F c)
    (by simpa [← bb_hill a ha, dk_bb_pos a ha, dk_append, dk_cons, List.append_assoc] using hs)
    (by simpa [img3, dk_bb, dk_append, dk_cons, List.append_assoc] using hy)
  simpa only [height_bb] using hQ

theorem Q_rule5 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym)
    (hx : pat5 p x r u a c w t) (hy : (sym y).rotate r = img5 u a c w t) :
    ∀ s, Q s (MMN.word y) + (if s ≤ a - 1 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt w then 1 else 0) := by
  obtain ⟨hr, hu, ha, hs, hp, hw, rest⟩ := hx
  have hQ := Q_swap_hills x y (by omega) r u (bb (a - 1)) [] w (F c) t
    hu (dyck_bb _) dyck_nil hw.1 (good_F c)
    (by simpa [← bb_hill a ha, dk_bb_pos a ha, dk_append, dk_cons, List.append_assoc] using hs)
    (by simpa [img5, dk_bb, dk_append, dk_cons, List.append_assoc] using hy)
  simpa only [height_bb] using hQ

theorem Q_rule6 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r b : ℕ) (w : List Bool) (t : List Sym) (hx : pat6 p x r b w t)
    (hy : (sym y).rotate r = img6 b w t) :
    ∀ s, Q s (MMN.word y) + (if s ≤ b - 1 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt w then 1 else 0) := by
  obtain ⟨hr, hb, hs, hp, hw, rest⟩ := hx
  have hQ := Q_swap_hills x y (by omega) r [] (bb (b - 1)) [true, false] w [] t
    dyck_nil (dyck_bb _) (dyck_hill [] dyck_nil) hw.1 good_nil
    (by simpa [← bb_hill b hb, dk_bb_pos b hb, dk_append, dk_cons, List.append_assoc] using hs)
    (by simpa [img6, dk_bb, dk_append, dk_cons, List.append_assoc] using hy)
  simpa only [height_bb] using hQ

theorem Q_rule7 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r c b e : ℕ) (w : List Bool) (t : List Sym) (hx : pat7 p x r c b e w t)
    (hy : (sym y).rotate r = img7 c b e w t) :
    ∀ s, Q s (MMN.word y) + (if s ≤ 0 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt w then 1 else 0) := by
  obtain ⟨hr, hs, hp, hw, rest⟩ := hx
  have hQ := Q_swap_hills x y (by omega) r [] [] [] w (F c ++ [.free] ++ dk (bb b) ++ F e) t
    dyck_nil dyck_nil dyck_nil hw.1 (good_append _ _ (good_append _ _ (good_append _ _ (good_F c) good_free) (good_dk _ (dyck_bb b))) (good_F e))
    (by simpa [dk_bb, dk_append, dk_cons, List.append_assoc] using hs)
    (by simpa [img7, dk_bb, dk_append, dk_cons, List.append_assoc] using hy)
  have hh : hgt [] = 0 := height_bb 0
  simpa only [hh] using hQ

end MMN.Rules
