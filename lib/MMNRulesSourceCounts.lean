import MMNRulesSwap

/-! Isolating the receiver block in the source count formulas. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem Q_source_block (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ)
    (P : List Sym) (w : List Bool) (t : List Sym) (hP : Good P) (hw : IsDyck w)
    (hs : (sym x).rotate r = P ++ [.free] ++ dk w ++ [.free] ++ t) :
    Good t ∧ ∀ s, Q s (MMN.word x) = SQ s P + MMN.bq s w + SQ s t := by
  have hP1 := good_append _ _ hP good_free
  have hP2 := good_append _ _ hP1 (good_dk w hw)
  have hP3 := good_append _ _ hP2 good_free
  have ht : Good t := good_tail x hx r _ t hP2 (by simpa [List.append_assoc] using hs)
  refine ⟨ht, ?_⟩
  intro s
  rw [Q_of_symbols x r _ hs (good_append _ _ hP3 ht) (by simp) s]
  rw [SQ_append _ _ _ hP3, SQ_append _ _ _ hP2, SQ_append _ _ _ hP1, SQ_append _ _ _ hP]
  simp [SQ_dk]

theorem source3 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat3 p x r a c w t) :
    Good t ∧ ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s (bb a) + SQ s t := by
  obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx
  obtain ⟨ht, hQ⟩ := Q_source_block x (by omega) r (dk (bb a) ++ F c) w t
    (good_append _ _ (good_dk _ (dyck_bb a)) (good_F c)) hw.1
    (by simpa [dk_bb_pos a ha, List.append_assoc] using hs)
  refine ⟨ht, fun s => ?_⟩
  rw [hQ, SQ_append _ _ _ (good_dk _ (dyck_bb a))]
  simp only [SQ_dk, SQ_F]
  omega

theorem source5 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym)
    (hx : pat5 p x r u a c w t) :
    Good t ∧ ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s u + MMN.bq s (bb a) + SQ s t := by
  obtain ⟨hr, hu, ha, hs, hp, hw, rest⟩ := hx
  have hP := good_append _ _ (good_dk _ hu) (good_dk _ (dyck_bb a))
  obtain ⟨ht, hQ⟩ := Q_source_block x (by omega) r (dk u ++ dk (bb a) ++ F c) w t
    (good_append _ _ hP (good_F c)) hw.1
    (by simpa [dk_bb_pos a ha, List.append_assoc] using hs)
  refine ⟨ht, fun s => ?_⟩
  rw [hQ, SQ_append _ _ _ hP, SQ_append _ _ _ (good_dk _ hu)]
  simp only [SQ_dk, SQ_F]
  omega

theorem source6 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r b : ℕ) (w : List Bool) (t : List Sym) (hx : pat6 p x r b w t) :
    Good t ∧ ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s (bb b) + MMN.bq s (bb 1) + SQ s t := by
  obtain ⟨hr, hb, hs, hp, hw, rest⟩ := hx
  obtain ⟨ht, hQ⟩ := Q_source_block x (by omega) r (dk (bb b) ++ dk (bb 1)) w t
    (good_append _ _ (good_dk _ (dyck_bb b)) (good_dk _ (dyck_bb 1))) hw.1
    (by simpa only [dk_bb_pos b hb, show dk (bb 1) = [.one, .zero] by simp [dk, bb],
      List.append_assoc, List.cons_append, List.nil_append] using hs)
  refine ⟨ht, fun s => ?_⟩
  rw [hQ, SQ_append _ _ _ (good_dk _ (dyck_bb b))]
  simp only [SQ_dk]
  omega

theorem source7 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r c b e : ℕ) (w : List Bool) (t : List Sym) (hx : pat7 p x r c b e w t) :
    Good t ∧ ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s (bb b) + MMN.bq s (bb 1) + SQ s t := by
  obtain ⟨hr, hs, hp, hw, rest⟩ := hx
  have h1 := good_dk (bb 1) (dyck_bb 1)
  have h2 := good_append _ _ h1 (good_F c)
  have h3 := good_append _ _ h2 good_free
  have h4 := good_append _ _ h3 (good_dk _ (dyck_bb b))
  obtain ⟨ht, hQ⟩ := Q_source_block x (by omega) r (dk (bb 1) ++ F c ++ [.free] ++ dk (bb b) ++ F e) w t
    (good_append _ _ h4 (good_F e)) hw.1
    (by simpa [dk_bb, O, Z, List.append_assoc] using hs)
  refine ⟨ht, fun s => ?_⟩
  rw [hQ, SQ_append _ _ _ h4, SQ_append _ _ _ h3, SQ_append _ _ _ h2, SQ_append _ _ _ h1]
  simp only [SQ_dk, SQ_F, SQ_free_cons, SQ_nil]
  omega

end MMN.Rules
