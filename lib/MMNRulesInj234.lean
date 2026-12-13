import MMNRulesInverseParsing

/-! Reverse parsing of rules 2, 3, and 4, including distinct image variants. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem rule_inj_two (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 2 v p x y) (h' : Rel 2 v' p x' y) : x = x' := by
  obtain ⟨r, a, t, hx, hy⟩ := h
  obtain ⟨r', a', t', hx', hy'⟩ := h'
  obtain ⟨hr, ha, hs, hp, hv, hav, hev⟩ := hx
  obtain ⟨hr', ha', hs', hp', hv', hav', hev'⟩ := hx'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hS : (sym y).rotate r = Sym.free :: (dk (bb (a-1)) ++ Sym.free :: (var3 v ++ t)) := by
    simpa [img2, dk_bb, List.append_assoc] using hy
  have hS' : (sym y).rotate r' = Sym.free :: (dk (bb (a'-1)) ++ Sym.free :: (var3 v' ++ t')) := by
    simpa [img2, dk_bb, List.append_assoc] using hy'
  obtain ⟨hrr, haa, ht⟩ := donor_anchor y (p-1) r r' a a' _ _ hr hr' ha ha' hS hS'
    (j-1) (j'-1) (by omega) (by omega) (hit_sub p r j 1 (by omega) hp) (hit_sub p r' j' 1 (by omega) hp')
  have htt := var3_tail_unique v v' t t' ht
  clear hav'; subst a'; subst r'; subst t'
  exact equal_images_of_rotation x x' r _ hs hs'

theorem rule_inj_three (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 3 v p x y) (h' : Rel 3 v' p x' y) : x = x' := by
  obtain ⟨r, a, c, w, t, hx, hy⟩ := h
  obtain ⟨r', a', c', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, ha, hs, hp, hav, hev, hc, hw⟩ := hx
  obtain ⟨hr', ha', hs', hp', hav', hev', hc', hw'⟩ := hx'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hS : (sym y).rotate r = Sym.free :: (dk (bb (a-1)) ++ Sym.free :: (F c ++ Sym.one :: (dk w ++ Sym.zero :: t))) := by
    simpa [img3, dk_bb, List.append_assoc] using hy
  have hS' : (sym y).rotate r' = Sym.free :: (dk (bb (a'-1)) ++ Sym.free :: (F c' ++ Sym.one :: (dk w' ++ Sym.zero :: t'))) := by
    simpa [img3, dk_bb, List.append_assoc] using hy'
  obtain ⟨hrr, haa, ht⟩ := donor_anchor y (p-1) r r' a a' _ _ hr hr' ha ha' hS hS'
    (j-1) (j'-1) (by omega) (by omega) (hit_sub p r j 1 (by omega) hp) (hit_sub p r' j' 1 (by omega) hp')
  obtain ⟨hcc, hwt⟩ := free_run_unique c c' _ _ rfl rfl ht
  obtain ⟨hww, htt⟩ := hill_prefix_unique w w' t t' hw.1 hw'.1 hwt
  clear hav'; subst a'; subst r'; subst c'; subst w'; subst t'
  exact equal_images_of_rotation x x' r _ hs hs'

theorem rule_inj_four (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 4 v p x y) (h' : Rel 4 v' p x' y) : x = x' := by
  obtain ⟨r, a, c, t, hx, hy⟩ := h
  obtain ⟨r', a', c', t', hx', hy'⟩ := h'
  obtain ⟨hr, ha, hs, hp, hv, hav, rest⟩ := hx
  obtain ⟨hr', ha', hs', hp', hv', hav', rest'⟩ := hx'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hS : (sym y).rotate r = Sym.free :: (dk (bb (a-1)) ++ Sym.free :: (var3 v ++ (F c ++ t))) := by
    simpa [img4, dk_bb, List.append_assoc] using hy
  have hS' : (sym y).rotate r' = Sym.free :: (dk (bb (a'-1)) ++ Sym.free :: (var3 v' ++ (F c' ++ t'))) := by
    simpa [img4, dk_bb, List.append_assoc] using hy'
  obtain ⟨hrr, haa, ht⟩ := donor_anchor y p r r' a a' _ _ hr hr' ha ha' hS hS'
    j j' (by omega) (by omega) hp hp'
  have htt := var3_tail_unique v v' _ _ ht
  clear hav'; subst a'; subst r'
  apply sym_injective
  apply List.rotate_injective r
  dsimp only
  rw [hs, hs']
  simp only [List.append_assoc]
  rw [htt]

end MMN.Rules
