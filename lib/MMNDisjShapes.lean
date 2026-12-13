import MMNDisjParse

/-! The six odd-domain rules in the same marked-mountain grammar. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

def Tail (c : ℕ) (w : List Bool) (t : List Sym) := F c ++ dk w ++ .free :: t

theorem tail_unique (c c' : ℕ) (w w' : List Bool) (t t' : List Sym)
    (hw : Dp w) (hw' : Dp w') (he : Tail c w t = Tail c' w' t') :
    c = c' ∧ w = w' ∧ t = t' := by
  have head (D : List Bool) (hD : Dp D) (T : List Sym) :
      (dk D ++ .free :: T).head? = some .one := by
    rw [List.head?_append, dk_head_one D hD]; rfl
  obtain ⟨hc,he⟩ := free_run_unique c c' _ _ (head w hw t) (head w' hw' t')
    (by simpa only [Tail, List.append_assoc] using he)
  obtain ⟨hw,ht⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) he
  exact ⟨hc,dk_injective hw,ht⟩

theorem tail_append (c : ℕ) (w : List Bool) (t U : List Sym) :
    Tail c w t ++ U = Tail c w (t ++ U) := by simp [Tail, List.append_assoc]

theorem hill4 {p : Fin n} {x : Finset (Fin n)} {r a c : ℕ} {t : List Sym}
    (h : pat4 p x r a c t) : Hill x p [] a (F 2 ++ F c ++ t) := by
  apply hill_of_hits x p r a []
  · simpa [dk_bb_pos a h.2.1, F, List.append_assoc] using h.2.2.1
  · simpa using h.2.2.2.1

theorem hill5 {p : Fin n} {x : Finset (Fin n)} {r a c : ℕ} {u w : List Bool} {t : List Sym}
    (h : pat5 p x r u a c w t) : Hill x p u a (Tail c w t) := by
  apply hill_of_hits x p r a u
  · simpa [Tail, dk_bb_pos a h.2.2.1, List.append_assoc, F_cons_append] using h.2.2.2.1
  · exact h.2.2.2.2.1

theorem hill6 {p : Fin n} {x : Finset (Fin n)} {r b : ℕ} {w : List Bool} {t : List Sym}
    (h : pat6 p x r b w t) : Hill x p (bb b) 1 (Tail 0 w t) := by
  apply hill_of_hits x p r 1 (bb b)
  · simpa only [Tail, dk_bb_pos b h.2.1, show dk (bb 1) = [.one,.zero] by rfl, F, List.replicate_zero, List.nil_append, List.append_assoc, List.cons_append] using h.2.2.1
  · simpa [bb, two_mul] using h.2.2.2.1

theorem hill7 {p : Fin n} {x : Finset (Fin n)} {r c b e : ℕ} {w : List Bool} {t : List Sym}
    (h : pat7 p x r c b e w t) : Hill x p [] 1 (Tail c (bb b) (Tail e w t)) := by
  apply hill_of_hits x p r 1 []
  · simpa [Tail, dk_bb, O, Z, List.append_assoc, F_cons_append] using h.2.1
  · simpa using h.2.2.1

theorem hill8 {p : Fin n} {x : Finset (Fin n)} {r c b e : ℕ} {u : List Bool}
    (h : pat8 p x r u c b e) : Hill x p u 1 (Tail c (bb b) (F e)) := by
  apply hill_of_hits x p r 1 u
  · simpa only [Tail, dk_bb_pos b h.2.2.1, show dk (bb 1) = [.one,.zero] by rfl, List.append_assoc, List.cons_append, List.nil_append, F_snoc] using h.2.2.2.1
  · exact h.2.2.2.2.1

theorem hill9 {p : Fin n} {x : Finset (Fin n)} {r c e : ℕ} {u : List Bool}
    (h : pat9 p x r u c e) : Hill x p u 1 (Tail (c+2) (bb 1) (F e)) := by
  apply hill_of_hits x p r 1 u
  · simpa [Tail, dk, bb, List.append_assoc, free_three, F_snoc] using h.2.2.1
  · exact h.2.2.2.1

/-- A final free symbol separates the reversed terminal Dyck block uniquely. -/
theorem terminal_dk_unique (u v : List Bool) (A B : List Sym)
    (hA : A.getLast? = some .free) (hB : B.getLast? = some .free)
    (h : A ++ dk u = B ++ dk v) : u = v := by
  obtain ⟨A', ha⟩ := List.getLast?_eq_some_iff.mp hA
  obtain ⟨B', hb⟩ := List.getLast?_eq_some_iff.mp hB
  have hh := congrArg List.reverse h
  rw [ha,hb] at hh
  have he : (dk u).reverse ++ .free :: A'.reverse = (dk v).reverse ++ .free :: B'.reverse := by
    simpa using hh
  have hd := (delimiter_unique _ _ _ _ (by simpa using free_not_mem_dk u)
    (by simpa using free_not_mem_dk v) he).1
  apply dk_injective
  simpa using congrArg List.reverse hd

theorem tail_last (c : ℕ) (w : List Bool) (t : List Sym) (ht : EndsF t) :
    (Tail c w t).getLast? = some .free := by
  simpa [Tail, List.append_assoc] using last_free_of_EndsF (F c ++ dk w) t ht

end MMN.Disj
