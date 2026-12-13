import MMNRulesUnique234

/-! Uniqueness for the rule with a variable Dyck prefix. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem rule_unique_five (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 5 v p x y) (h' : Rel 5 v p x y') : y = y' := by
  obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
  obtain ⟨r', u', a', c', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, hu, ha, hs, hp, hw, htf, hav, rest⟩ := hx
  obtain ⟨hr', hu', ha', hs', hp', hw', htf', hav', rest'⟩ := hx'
  have haa : a' = a := hav'.trans hav.symm
  clear hav'
  subst a'
  have hS0 : (sym x).rotate r = dk (u ++ bb a) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t := by
    simpa only [dk_append, dk_bb_pos a ha, List.append_assoc] using hs
  have hS0' : (sym x).rotate r' = dk (u' ++ bb a) ++ F c' ++ [.free] ++ dk w' ++ [.free] ++ t' := by
    simpa only [dk_append, dk_bb_pos a ha, List.append_assoc] using hs'
  have hS : (sym x).rotate r = dk (u ++ bb a) ++ .free :: (F c ++ dk w ++ .free :: t) := by
    simpa [List.append_assoc, F_cons_append] using hS0
  have hS' : (sym x).rotate r' = dk (u' ++ bb a) ++ .free :: (F c' ++ dk w' ++ .free :: t') := by
    simpa [List.append_assoc, F_cons_append] using hS0'
  have hlast : (dk (u ++ bb a) ++ .free :: (F c ++ dk w ++ .free :: t)).getLast? = some .free := by
    rw [← hS, hS0]
    exact last_free_of_EndsF (dk (u ++ bb a) ++ F c ++ [.free] ++ dk w) t htf
  have hlast' : (dk (u' ++ bb a) ++ .free :: (F c' ++ dk w' ++ .free :: t')).getLast? = some .free := by
    rw [← hS', hS0']
    exact last_free_of_EndsF (dk (u' ++ bb a) ++ F c' ++ [.free] ++ dk w') t' htf'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hrr := dk_anchor x p r r' (u ++ bb a) (u' ++ bb a) _ _ hr hr' hS hS'
    hlast hlast' j j' (by simp [bb]; omega) (by simp [bb]; omega) hp hp'
  subst r'
  obtain ⟨hD, _⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) (hS.symm.trans hS')
  have huu : u = u' := List.append_cancel_right (dk_injective hD)
  subst u'
  have he : dk (u ++ bb a) ++ (F c ++ [.free] ++ dk w ++ [.free] ++ t) =
      dk (u ++ bb a) ++ (F c' ++ [.free] ++ dk w' ++ [.free] ++ t') := by
    simpa only [List.append_assoc] using hS0.symm.trans hS0'
  obtain ⟨hcc, hww, htt⟩ := free_dyck_tail_unique c c' w w' t t' hw hw' (List.append_cancel_left he)
  subst c'; subst w'; subst t'
  exact equal_images_of_rotation y y' r _ hy hy'

end MMN.Rules
