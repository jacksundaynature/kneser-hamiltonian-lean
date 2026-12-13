import MMNRules
import MMNGlue

/-! Elementary domain separation, derived from the marked symbol and the first free run. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem pat_index (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (h : Pat i p x) :
    1 ≤ i ∧ i ≤ 9 := by
  unfold Pat at h
  split at h <;> simp_all

theorem rel_pat (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel i v p x y) : Pat i p x := by
  unfold MMN.Rules.Rel at h
  split at h <;> simp_all only [Pat] <;> aesop

/-- Read an arbitrary position inside a constant segment of a displayed rotation. -/
theorem marked_replicate (x : Finset (Fin n)) (p : Fin n) (r m : ℕ)
    (A B : List Sym) (s : Sym)
    (he : (sym x).rotate r = A ++ List.replicate m s ++ B)
    (hp : hits p r A.length (A.length + m)) : symAt x p = s := by
  obtain ⟨j, hj0, hj, hp⟩ := hp
  have hget := symbol_get x r _ he j (by simp; omega)
  rw [hp] at hget
  rw [List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by omega)] at hget
  simpa using hget

theorem pat1_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 1 p x) :
    symAt x p = .free := by
  obtain ⟨r, u, hr, hu, hs, hp⟩ := h
  apply marked_replicate x p r 1 (dk u) (.one :: .zero :: F (ell x - 1)) .free
  · simpa [List.append_assoc] using hs
  · simpa [dk] using hp

theorem pat2_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 2 p x) :
    symAt x p = .zero := by
  obtain ⟨r, a, t, hr, ha, hs, hp, _⟩ := h
  have hs' : (sym x).rotate r = O a ++ Z a ++ (F 3 ++ t) := by
    rw [← dk_bb] ; simpa only [dk_bb_pos a ha, List.append_assoc] using hs
  apply marked_replicate x p r a (O a) (F 3 ++ t) .zero hs'
  simpa [O, two_mul] using hp

theorem pat3_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 3 p x) :
    symAt x p = .zero := by
  obtain ⟨r, a, c, w, t, hr, ha, hs, hp, _⟩ := h
  have hs' : (sym x).rotate r = O a ++ Z a ++ (F c ++ [.free] ++ dk w ++ [.free] ++ t) := by
    rw [← dk_bb] ; simpa only [dk_bb_pos a ha, List.append_assoc] using hs
  apply marked_replicate x p r a (O a) _ .zero hs'
  simpa [O, two_mul] using hp

theorem pat4_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 4 p x) :
    symAt x p = .one := by
  obtain ⟨r, a, c, t, hr, ha, hs, hp, _⟩ := h
  have hs' : (sym x).rotate r = [] ++ O a ++ (Z a ++ F 3 ++ F c ++ t) := by
    simp only [List.nil_append, List.append_assoc]
    rw [← List.append_assoc (O a) (Z a), ← dk_bb]
    simpa only [dk_bb_pos a ha, List.append_assoc] using hs
  exact marked_replicate x p r a [] _ .one hs' (by simpa using hp)

theorem pat5_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 5 p x) :
    symAt x p = .one := by
  obtain ⟨r, u, a, c, w, t, hr, hu, ha, hs, hp, _⟩ := h
  have hs' : (sym x).rotate r = dk u ++ O a ++ (Z a ++ F c ++ [.free] ++ dk w ++ [.free] ++ t) := by
    have hh : dk u ++ O a ++ (Z a ++ F c ++ [.free] ++ dk w ++ [.free] ++ t) =
        dk u ++ dk (bb a) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t := by
      simp only [dk_bb, List.append_assoc]
    rw [hh]
    simpa only [dk_bb_pos a ha, List.append_assoc] using hs
  apply marked_replicate x p r a (dk u) _ .one hs'
  simpa [dk] using hp

theorem pat6_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 6 p x) :
    symAt x p = .one := by
  obtain ⟨r, b, w, t, hr, hb, hs, hp, _⟩ := h
  have hs' : (sym x).rotate r = dk (bb b) ++ List.replicate 1 Sym.one ++
      (.zero :: .free :: (dk w ++ .free :: t)) := by
    simpa [dk_bb_pos b hb, List.append_assoc] using hs
  apply marked_replicate x p r 1 (dk (bb b)) _ .one hs'
  simpa [dk, bb, two_mul] using hp

theorem pat7_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 7 p x) :
    symAt x p = .one := by
  obtain ⟨r, c, b, e, w, t, hr, hs, hp, _⟩ := h
  apply marked_replicate x p r 1 []
    (.zero :: (F c ++ [.free] ++ O b ++ Z b ++ F e ++ [.free] ++ dk w ++ [.free] ++ t)) .one
  · simpa [List.append_assoc] using hs
  · exact hp

theorem pat8_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 8 p x) :
    symAt x p = .one := by
  obtain ⟨r, u, c, b, e, hr, hu, hb, hs, hp, _⟩ := h
  apply marked_replicate x p r 1 (dk u)
    (.zero :: .free :: (F c ++ [.one] ++ O (b-1) ++ Z (b-1) ++ [.zero] ++ F e ++ [.free])) .one
  · simpa [List.append_assoc] using hs
  · simpa [dk] using hp

theorem pat9_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 9 p x) :
    symAt x p = .one := by
  obtain ⟨r, u, c, e, hr, hu, hs, hp, _⟩ := h
  apply marked_replicate x p r 1 (dk u)
    (.zero :: (F c ++ F 3 ++ [.one, .zero] ++ F e ++ [.free])) .one
  · simpa [List.append_assoc] using hs
  · simpa [dk] using hp

theorem pat_symbol (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (h : Pat i p x) :
    symAt x p = if i = 1 then .free else if i ≤ 3 then .zero else .one := by
  obtain ⟨hil, hiu⟩ := pat_index i p x h
  interval_cases i
  · simpa using pat1_symbol p x h
  · simpa using pat2_symbol p x h
  · simpa using pat3_symbol p x h
  · simpa using pat4_symbol p x h
  · simpa using pat5_symbol p x h
  · simpa using pat6_symbol p x h
  · simpa using pat7_symbol p x h
  · simpa using pat8_symbol p x h
  · simpa using pat9_symbol p x h

/-- Rules 2 and 3 differ at the first or second symbol after their common free anchor. -/
theorem not_pat2_pat3 (p : Fin n) (x : Finset (Fin n))
    (h2 : Pat 2 p x) (h3 : Pat 3 p x) : False := by
  obtain ⟨r, a, t, hr, ha, hs, hp, hv, hav, heven⟩ := h2
  obtain ⟨r', a', c, w, t', hr', ha', hs', hp', hav', heven', hc, hw⟩ := h3
  have haa : a' = a := hav'.trans hav.symm
  clear hav'
  subst a'
  have hS : (sym x).rotate r = dk (bb a) ++ .free :: .free :: .free :: t := by
    simpa [dk_bb_pos a ha, F, List.append_assoc] using hs
  have hS' : (sym x).rotate r' = dk (bb a) ++ .free :: (F c ++ dk w ++ .free :: t') := by
    simpa [dk_bb_pos a ha, List.append_assoc, F_cons_append] using hs'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hrr := mountain_anchor x p r r' a _ _ hr hr' hS hS' j j' hj hj' hp hp'
  subst r'
  have ht : .free :: .free :: t = F c ++ dk w ++ .free :: t' := by
    simpa using List.append_cancel_left (hS.symm.trans hS')
  have hhead : (dk w ++ .free :: t').head? = some .one := by
    rw [List.head?_append, dk_head_one w hw]; rfl
  interval_cases c
  · have hh := congrArg List.head? ht
    simp [F, hhead] at hh
  · have hh := congrArg (fun L : List Sym => L.tail.head?) ht
    simp [F, hhead] at hh

/-- The only domain collisions not settled here involve two distinct rules in 4,...,9. -/
theorem dom_disjoint_reduction (i j : ℕ) (p : Fin n) (x : Finset (Fin n))
    (hi : Pat i p x) (hj : Pat j p x) : i = j ∨ (4 ≤ i ∧ 4 ≤ j) := by
  obtain ⟨hil, hiu⟩ := pat_index i p x hi
  obtain ⟨hjl, hju⟩ := pat_index j p x hj
  have he := (pat_symbol i p x hi).symm.trans (pat_symbol j p x hj)
  by_cases h : i = j
  · exact Or.inl h
  right
  by_contra hh
  have hb : i ≤ 3 ∨ j ≤ 3 := by omega
  interval_cases i <;> interval_cases j <;> simp_all
  all_goals first | exact not_pat2_pat3 p x hi hj | exact not_pat2_pat3 p x hj hi

end MMN.Disj

#print axioms MMN.Disj.dom_disjoint_reduction
