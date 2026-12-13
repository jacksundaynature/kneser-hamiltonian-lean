import MMNRulesUnique234

/-! Uniqueness for the two rules with a final free separator and a marked final hill. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem anchor_u_ten (x : Finset (Fin n)) (p : Fin n) (r r' : ℕ) (u u' : List Bool) (B B' : List Sym)
    (hr : r < n) (hr' : r' < n)
    (he : (sym x).rotate r = dk (u ++ [true, false]) ++ Sym.free :: B)
    (he' : (sym x).rotate r' = dk (u' ++ [true, false]) ++ Sym.free :: B')
    (hlast : (dk (u ++ [true, false]) ++ Sym.free :: B).getLast? = some Sym.free)
    (hlast' : (dk (u' ++ [true, false]) ++ Sym.free :: B').getLast? = some Sym.free)
    (hp : hits p r u.length (u.length + 1)) (hp' : hits p r' u'.length (u'.length + 1)) :
    r = r' ∧ u = u' ∧ B = B' := by
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hrr := dk_anchor x p r r' _ _ B B' hr hr' he he' hlast hlast' j j'
    (by simp; omega) (by simp; omega) hp hp'
  subst r'
  obtain ⟨hD, hB⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) (he.symm.trans he')
  exact ⟨rfl, List.append_cancel_right (dk_injective hD), hB⟩

theorem rule_unique_eight (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 8 v p x y) (h' : Rel 8 v p x y') : y = y' := by
  obtain ⟨r, u, c, b, e, hx, hy⟩ := h
  obtain ⟨r', u', c', b', e', hx', hy'⟩ := h'
  obtain ⟨hr, hu, hb, hs, hp, hv, hbv, rest⟩ := hx
  obtain ⟨hr', hu', hb', hs', hp', hv', hbv', rest'⟩ := hx'
  have hbb : b' = b := hbv'.trans hbv.symm
  clear hbv'
  subst b'
  have hS : (sym x).rotate r = dk (u ++ [true, false]) ++ Sym.free :: (F c ++ dk (bb b) ++ F e ++ [Sym.free]) := by
    simpa [dk_append, dk_cons, dk_bb_pos b hb, List.append_assoc] using hs
  have hS' : (sym x).rotate r' = dk (u' ++ [true, false]) ++ Sym.free :: (F c' ++ dk (bb b) ++ F e' ++ [Sym.free]) := by
    simpa [dk_append, dk_cons, dk_bb_pos b hb, List.append_assoc] using hs'
  have hlast : (dk (u ++ [true, false]) ++ Sym.free :: (F c ++ dk (bb b) ++ F e ++ [Sym.free])).getLast? = some Sym.free := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
      last_free_of_EndsF (dk (u ++ [true, false]) ++ [Sym.free] ++ F c ++ dk (bb b) ++ F e) [] (Or.inl rfl)
  have hlast' : (dk (u' ++ [true, false]) ++ Sym.free :: (F c' ++ dk (bb b) ++ F e' ++ [Sym.free])).getLast? = some Sym.free := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
      last_free_of_EndsF (dk (u' ++ [true, false]) ++ [Sym.free] ++ F c' ++ dk (bb b) ++ F e') [] (Or.inl rfl)
  obtain ⟨hrr, huu, he⟩ := anchor_u_ten x p r r' u u' _ _ hr hr' hS hS' hlast hlast' hp hp'
  subst r'; subst u'
  have hbd : Dp (bb b) := ⟨dyck_bb b, by simp only [ne_eq, bb_eq_nil]; omega⟩
  have hhead (e : ℕ) : (dk (bb b) ++ (F e ++ [Sym.free])).head? = some Sym.one := by
    rw [List.head?_append, dk_head_one (bb b) hbd]; rfl
  have he' : F c ++ (dk (bb b) ++ (F e ++ [Sym.free])) = F c' ++ (dk (bb b) ++ (F e' ++ [Sym.free])) := by
    simpa only [List.append_assoc] using he
  obtain ⟨hcc, het⟩ := free_run_unique c c' _ _ (hhead e) (hhead e') he'
  have hee : e = e' := by
    have hh := congrArg List.length het
    simp only [List.length_append, F, List.length_replicate, List.length_cons, List.length_nil] at hh
    omega
  subst c'; subst e'
  exact equal_images_of_rotation y y' r _ hy hy'

theorem free_three (c : ℕ) : F c ++ F 3 = Sym.free :: F (c + 2) := by
  change List.replicate c Sym.free ++ List.replicate 3 Sym.free = Sym.free :: List.replicate (c + 2) Sym.free
  rw [← List.replicate_add, show c + 3 = (c + 2) + 1 by omega, List.replicate_succ]

theorem rule_unique_nine (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 9 v p x y) (h' : Rel 9 v p x y') : y = y' := by
  obtain ⟨r, u, c, e, hx, hy⟩ := h
  obtain ⟨r', u', c', e', hx', hy'⟩ := h'
  obtain ⟨hr, hu, hs, hp, rest⟩ := hx
  obtain ⟨hr', hu', hs', hp', rest'⟩ := hx'
  have hS0 : (sym x).rotate r = dk (u ++ [true, false]) ++ (F c ++ F 3) ++ [Sym.one, Sym.zero] ++ F e ++ [Sym.free] := by
    simpa [dk_append, dk_cons, List.append_assoc] using hs
  have hS0' : (sym x).rotate r' = dk (u' ++ [true, false]) ++ (F c' ++ F 3) ++ [Sym.one, Sym.zero] ++ F e' ++ [Sym.free] := by
    simpa [dk_append, dk_cons, List.append_assoc] using hs'
  have hS : (sym x).rotate r = dk (u ++ [true, false]) ++ Sym.free :: (F (c + 2) ++ [Sym.one, Sym.zero] ++ F e ++ [Sym.free]) := by
    simpa only [free_three, List.append_assoc, List.cons_append] using hS0
  have hS' : (sym x).rotate r' = dk (u' ++ [true, false]) ++ Sym.free :: (F (c' + 2) ++ [Sym.one, Sym.zero] ++ F e' ++ [Sym.free]) := by
    simpa only [free_three, List.append_assoc, List.cons_append] using hS0'
  have hlast : (dk (u ++ [true, false]) ++ Sym.free :: (F (c + 2) ++ [Sym.one, Sym.zero] ++ F e ++ [Sym.free])).getLast? = some Sym.free := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
      last_free_of_EndsF (dk (u ++ [true, false]) ++ [Sym.free] ++ F (c + 2) ++ [Sym.one, Sym.zero] ++ F e) [] (Or.inl rfl)
  have hlast' : (dk (u' ++ [true, false]) ++ Sym.free :: (F (c' + 2) ++ [Sym.one, Sym.zero] ++ F e' ++ [Sym.free])).getLast? = some Sym.free := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
      last_free_of_EndsF (dk (u' ++ [true, false]) ++ [Sym.free] ++ F (c' + 2) ++ [Sym.one, Sym.zero] ++ F e') [] (Or.inl rfl)
  obtain ⟨hrr, huu, he⟩ := anchor_u_ten x p r r' u u' _ _ hr hr' hS hS' hlast hlast' hp hp'
  subst r'; subst u'
  have he' : F (c + 2) ++ (Sym.one :: Sym.zero :: (F e ++ [Sym.free])) =
      F (c' + 2) ++ (Sym.one :: Sym.zero :: (F e' ++ [Sym.free])) := by
    simpa [List.append_assoc] using he
  obtain ⟨hcc, het⟩ := free_run_unique (c + 2) (c' + 2) _ _ rfl rfl he'
  have hcc' : c = c' := by omega
  have hee : e = e' := by
    have hh := congrArg List.length het
    simp only [List.length_append, F, List.length_replicate, List.length_cons, List.length_nil] at hh
    omega
  subst c'; subst e'
  exact equal_images_of_rotation y y' r _ hy hy'

end MMN.Rules
