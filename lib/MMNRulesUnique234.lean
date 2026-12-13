import MMNRulesRunParsing

/-! Uniqueness for the rules whose leading mountain has the smallest speed. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem F_cons_append (c : ℕ) (L : List Sym) : F c ++ .free :: L = .free :: (F c ++ L) := by
  simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
    congrArg (fun a => a ++ L) (F_snoc c)

theorem rule_unique_two (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 2 v p x y) (h' : Rel 2 v p x y') : y = y' := by
  obtain ⟨r, a, t, hx, hy⟩ := h
  obtain ⟨r', a', t', hx', hy'⟩ := h'
  obtain ⟨hr, ha, hs, hp, hv, hav, hev⟩ := hx
  obtain ⟨hr', ha', hs', hp', hv', hav', hev'⟩ := hx'
  have haa : a' = a := hav'.trans hav.symm
  clear hav'
  subst a'
  have hS : (sym x).rotate r = dk (bb a) ++ .free :: .free :: .free :: t := by
    simpa [dk_bb_pos a ha, F, List.append_assoc] using hs
  have hS' : (sym x).rotate r' = dk (bb a) ++ .free :: .free :: .free :: t' := by
    simpa [dk_bb_pos a ha, F, List.append_assoc] using hs'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hrr := mountain_anchor x p r r' a _ _ hr hr' hS hS' j j' hj hj' hp hp'
  subst r'
  have htt : t = t' := by simpa using List.append_cancel_left (hS.symm.trans hS')
  subst t'
  exact equal_images_of_rotation y y' r _ hy hy'

theorem rule_unique_four (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 4 v p x y) (h' : Rel 4 v p x y') : y = y' := by
  obtain ⟨r, a, c, t, hx, hy⟩ := h
  obtain ⟨r', a', c', t', hx', hy'⟩ := h'
  obtain ⟨hr, ha, hs, hp, hv, hav, rest⟩ := hx
  obtain ⟨hr', ha', hs', hp', hv', hav', rest'⟩ := hx'
  have haa : a' = a := hav'.trans hav.symm
  clear hav'
  subst a'
  have hS : (sym x).rotate r = dk (bb a) ++ .free :: .free :: .free :: (F c ++ t) := by
    simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
      List.append_assoc, List.cons_append, List.nil_append] using hs
  have hS' : (sym x).rotate r' = dk (bb a) ++ .free :: .free :: .free :: (F c' ++ t') := by
    simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
      List.append_assoc, List.cons_append, List.nil_append] using hs'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hrr := mountain_anchor x p r r' a _ _ hr hr' hS hS' j j' (by omega) (by omega) hp hp'
  subst r'
  have htt : F c ++ t = F c' ++ t' := by simpa using List.append_cancel_left (hS.symm.trans hS')
  apply sym_injective
  apply List.rotate_injective r
  dsimp only
  rw [hy, hy']
  simp only [img4, List.append_assoc]
  rw [htt]

theorem rule_unique_three (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 3 v p x y) (h' : Rel 3 v p x y') : y = y' := by
  obtain ⟨r, a, c, w, t, hx, hy⟩ := h
  obtain ⟨r', a', c', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx
  obtain ⟨hr', ha', hs', hp', hav', heven', hc', hw'⟩ := hx'
  have haa : a' = a := hav'.trans hav.symm
  clear hav'
  subst a'
  have hS0 : (sym x).rotate r = dk (bb a) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t := by
    simpa only [dk_bb_pos a ha, List.append_assoc] using hs
  have hS0' : (sym x).rotate r' = dk (bb a) ++ F c' ++ [.free] ++ dk w' ++ [.free] ++ t' := by
    simpa only [dk_bb_pos a ha, List.append_assoc] using hs'
  have hS : (sym x).rotate r = dk (bb a) ++ .free :: (F c ++ dk w ++ .free :: t) := by
    simpa [List.append_assoc, F_cons_append] using hS0
  have hS' : (sym x).rotate r' = dk (bb a) ++ .free :: (F c' ++ dk w' ++ .free :: t') := by
    simpa [List.append_assoc, F_cons_append] using hS0'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hrr := mountain_anchor x p r r' a _ _ hr hr' hS hS' j j' hj hj' hp hp'
  subst r'
  have he : dk (bb a) ++ (F c ++ [.free] ++ dk w ++ [.free] ++ t) =
      dk (bb a) ++ (F c' ++ [.free] ++ dk w' ++ [.free] ++ t') := by
    simpa only [List.append_assoc] using hS0.symm.trans hS0'
  obtain ⟨hcc, hww, htt⟩ := free_dyck_tail_unique c c' w w' t t' hw hw' (List.append_cancel_left he)
  subst c'; subst w'; subst t'
  exact equal_images_of_rotation y y' r _ hy hy'

end MMN.Rules
