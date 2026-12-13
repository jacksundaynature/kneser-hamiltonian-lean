import MMNRulesUnique89

/-! Reverse parsing for rule 9. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem rule_inj_nine (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 9 v p x y) (h' : Rel 9 v' p x' y) : x = x' := by
  obtain ⟨r, u, c, e, hx, hy⟩ := h
  obtain ⟨r', u', c', e', hx', hy'⟩ := h'
  obtain ⟨hr, hu, hs, hp, rest⟩ := hx
  obtain ⟨hr', hu', hs', hp', rest'⟩ := hx'
  let B := Sym.free :: (F c ++ [Sym.one, Sym.zero, Sym.free, Sym.one, Sym.zero] ++ F e ++ [Sym.free])
  let B' := Sym.free :: (F c' ++ [Sym.one, Sym.zero, Sym.free, Sym.one, Sym.zero] ++ F e' ++ [Sym.free])
  have hS : (sym y).rotate r = dk u ++ Sym.free :: B := by simp [B, img9, List.append_assoc] at hy ⊢; exact hy
  have hS' : (sym y).rotate r' = dk u' ++ Sym.free :: B' := by simp [B', img9, List.append_assoc] at hy' ⊢; exact hy'
  have hlast : (dk u ++ Sym.free :: B).getLast? = some Sym.free := by
    rw [← hS, hy]
    unfold img9
    rw [List.getLast?_append]; simp
  have hlast' : (dk u' ++ Sym.free :: B').getLast? = some Sym.free := by
    rw [← hS', hy']
    unfold img9
    rw [List.getLast?_append]; simp
  have hlu : 0 < u.length := List.length_pos_iff.mpr hu.2
  have hlu' : 0 < u'.length := List.length_pos_iff.mpr hu'.2
  obtain ⟨j, hj0, hj1, hj⟩ := hp
  obtain ⟨j', hj0', hj1', hj'⟩ := hp'
  have hje : j = u.length := by omega
  have hje' : j' = u'.length := by omega
  have hp0 : ((r + (u.length - 1) : ℕ) : Fin n) = p - 1 := by
    rw [← hj, hje, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ u.length)]
    push_cast
    ring
  have hp0' : ((r' + (u'.length - 1) : ℕ) : Fin n) = p - 1 := by
    rw [← hj', hje', Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ u'.length)]
    push_cast
    ring
  have hrr := dk_anchor y (p - 1) r r' u u' B B' hr hr' hS hS' hlast hlast'
    (u.length - 1) (u'.length - 1) (by omega) (by omega) hp0 hp0'
  subst r'
  obtain ⟨hU, hB⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) (hS.symm.trans hS')
  have huu := dk_injective hU
  subst u'
  have he : F c ++ (Sym.one :: Sym.zero :: Sym.free :: Sym.one :: Sym.zero :: (F e ++ [Sym.free])) =
      F c' ++ (Sym.one :: Sym.zero :: Sym.free :: Sym.one :: Sym.zero :: (F e' ++ [Sym.free])) := by
    simpa [B, B', List.append_assoc] using hB
  obtain ⟨hcc, het⟩ := free_run_unique c c' _ _ rfl rfl he
  have hee : e = e' := by
    have hh := congrArg List.length het
    simp only [List.length_append, F, List.length_replicate, List.length_cons, List.length_nil] at hh
    omega
  subst c'; subst e'
  exact equal_images_of_rotation x x' r _ hs hs'

end MMN.Rules
