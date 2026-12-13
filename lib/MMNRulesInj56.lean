import MMNRulesInverseParsing

/-! Reverse parsing after moving a Dyck prefix to the end of the cyclic string. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem rotate_after_prefix (x : Finset (Fin n)) (r : ℕ) (A B : List Sym)
    (he : (sym x).rotate r = A ++ B) :
    (sym x).rotate ((r + A.length) % n) = B ++ A := by
  have hm := List.rotate_mod (sym x) (r + A.length)
  simp only [sym_length] at hm
  rw [hm, ← List.rotate_rotate, he, List.rotate_append_length_eq]

theorem fin_cast_mod (z : ℕ) : ((z % n : ℕ) : Fin n) = (z : Fin n) := by
  ext
  simp

theorem dk_length (u : List Bool) : (dk u).length = u.length := by simp [dk]

theorem rule_inj_five (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 5 v p x y) (h' : Rel 5 v' p x' y) : x = x' := by
  obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
  obtain ⟨r', u', a', c', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, hu, ha, hs, hp, hw, ht, hav, rest⟩ := hx
  obtain ⟨hr', hu', ha', hs', hp', hw', ht', hav', rest'⟩ := hx'
  let q := (r + u.length) % n
  let q' := (r' + u'.length) % n
  let T := t ++ dk u
  let T' := t' ++ dk u'
  have hq : q < n := Nat.mod_lt _ (Nat.pos_of_neZero n)
  have hq' : q' < n := Nat.mod_lt _ (Nat.pos_of_neZero n)
  have hS : (sym y).rotate q = Sym.free :: (dk (bb (a-1)) ++ Sym.free :: (F c ++ Sym.one :: (dk w ++ Sym.zero :: T))) := by
    have hh := rotate_after_prefix y r (dk u) _ (by simpa only [img5, List.append_assoc] using hy)
    simpa [q, T, dk_bb, dk_length, List.append_assoc] using hh
  have hS' : (sym y).rotate q' = Sym.free :: (dk (bb (a'-1)) ++ Sym.free :: (F c' ++ Sym.one :: (dk w' ++ Sym.zero :: T'))) := by
    have hh := rotate_after_prefix y r' (dk u') _ (by simpa only [img5, List.append_assoc] using hy')
    simpa [q', T', dk_bb, dk_length, List.append_assoc] using hh
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hpq : ((q + (j-u.length) : ℕ) : Fin n) = p := by
    rw [← hp]
    simp only [q, Nat.cast_add, fin_cast_mod]
    rw [Nat.cast_sub hj0]
    ring
  have hpq' : ((q' + (j'-u'.length) : ℕ) : Fin n) = p := by
    rw [← hp']
    simp only [q', Nat.cast_add, fin_cast_mod]
    rw [Nat.cast_sub hj0']
    ring
  obtain ⟨hqq, haa, hB⟩ := donor_anchor y p q q' a a' _ _ hq hq' ha ha' hS hS'
    (j-u.length) (j'-u'.length) (by omega) (by omega) hpq hpq'
  obtain ⟨hcc, hwt⟩ := free_run_unique c c' _ _ rfl rfl hB
  obtain ⟨hww, hTT⟩ := hill_prefix_unique w w' T T' hw.1 hw'.1 hwt
  have hX : (sym x).rotate q = dk (bb a) ++ F c ++ Sym.free :: (dk w ++ Sym.free :: T) := by
    have hh := rotate_after_prefix x r (dk u) _ (by simpa only [List.append_assoc] using hs)
    simpa [q, T, dk_bb_pos a ha, dk_length, List.append_assoc] using hh
  have hX' : (sym x').rotate q' = dk (bb a') ++ F c' ++ Sym.free :: (dk w' ++ Sym.free :: T') := by
    have hh := rotate_after_prefix x' r' (dk u') _ (by simpa only [List.append_assoc] using hs')
    simpa [q', T', dk_bb_pos a' ha', dk_length, List.append_assoc] using hh
  apply sym_injective
  apply List.rotate_injective q
  dsimp only
  rw [hX, hqq, hX', haa, hcc, hww, hTT]

theorem rule_inj_six (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 6 v p x y) (h' : Rel 6 v' p x' y) : x = x' := by
  obtain ⟨r, b, w, t, hx, hy⟩ := h
  obtain ⟨r', b', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, hb, hs, hp, hw, rest⟩ := hx
  obtain ⟨hr', hb', hs', hp', hw', rest'⟩ := hx'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hS : (sym y).rotate r = Sym.free :: (dk (bb (b-1)) ++ Sym.free :: (Sym.one :: Sym.zero :: Sym.one :: (dk w ++ Sym.zero :: t))) := by
    simpa [img6, dk_bb, List.append_assoc] using hy
  have hS' : (sym y).rotate r' = Sym.free :: (dk (bb (b'-1)) ++ Sym.free :: (Sym.one :: Sym.zero :: Sym.one :: (dk w' ++ Sym.zero :: t'))) := by
    simpa [img6, dk_bb, List.append_assoc] using hy'
  obtain ⟨hrr, hbb, hB⟩ := donor_anchor y (p-2) r r' b b' _ _ hr hr' hb hb' hS hS'
    (j-2) (j'-2) (by omega) (by omega) (hit_sub p r j 2 (by omega) hp) (hit_sub p r' j' 2 (by omega) hp')
  have hwt : Sym.one :: (dk w ++ Sym.zero :: t) = Sym.one :: (dk w' ++ Sym.zero :: t') := by simpa using hB
  obtain ⟨hww, htt⟩ := hill_prefix_unique w w' t t' hw.1 hw'.1 hwt
  subst r'; subst b'; subst w'; subst t'
  exact equal_images_of_rotation x x' r _ hs hs'

end MMN.Rules
