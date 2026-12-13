import MMNDisjChi

/-! Existence of the free-run parses used in the coverage decision tree. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- Parse the first nonempty block, or a free run with one terminal Dyck block. -/
theorem good_leading (L : List Sym) (h : Good L) :
    (∃ c u, IsDyck u ∧ L = F c ++ dk u) ∨
    (∃ c w T, Dp w ∧ Good T ∧ L = Tail c w T) := by
  obtain ⟨D,Ds,hD,hDs,he⟩ := good_blocks L h
  cases Ds with
  | nil => exact Or.inl ⟨0,D,hD,by simpa [F] using he⟩
  | cons E Es =>
    have he' : L = dk D ++ .free :: (dk E ++ symU Es) := by simpa using he
    have hT := (good_split (dk D) (.free :: (dk E ++ symU Es)) (he' ▸ h)
      (by simpa using hD.1)).2
    have hT' := (good_free_cons _).mp hT
    by_cases hd : D = []
    · subst D
      have he'' : L = .free :: (dk E ++ symU Es) := by simpa using he'
      have hlen : (dk E ++ symU Es).length < L.length := by rw [he'']; simp
      rcases good_leading (dk E ++ symU Es) hT' with ⟨c,u,hu,ht⟩ | ⟨c,w,T,hw,hT,ht⟩
      · exact Or.inl ⟨c+1,u,hu,by rw [he'',ht]; simp [F,List.replicate_succ]⟩
      · exact Or.inr ⟨c+1,w,T,hw,hT,by rw [he'',ht]; simp [Tail,F,List.replicate_succ,List.append_assoc]⟩
    · exact Or.inr ⟨0,D,dk E ++ symU Es,⟨hD,hd⟩,hT',by simpa [Tail,F] using he'⟩
termination_by L.length

/-- Remove the final Dyck block; everything before it ends in a free symbol. -/
theorem good_trailing (L : List Sym) (h : Good L) :
    ∃ T u, Good T ∧ EndsF T ∧ IsDyck u ∧ L = T ++ dk u := by
  obtain ⟨D,Ds,hD,hDs,he⟩ := good_blocks L h
  by_cases hd : Ds = []
  · subst Ds
    exact ⟨[],D,good_nil,Or.inl rfl,hD,by simpa using he⟩
  · obtain ⟨P,hP⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hd)
    let u := Ds.getLast hd
    have hu : IsDyck u := hDs u (List.getLast_mem hd)
    have he' : L = (dk D ++ symU P ++ [.free]) ++ dk u := by
      rw [he,hP]
      simp [u,List.append_assoc]
    refine ⟨_,u,?_,?_,hu,he'⟩
    · exact good_prefix _ _ (he' ▸ h) (by simpa using hu.1)
    · right; simp

/-- An arbitrary displayed mountain has the same total free count as its tail plus one. -/
theorem mountain_free_count {x : Finset (Fin n)} {r a : ℕ} {T : List Sym}
    (hn : 2*x.card < n) (hs : (sym x).rotate r = dk (bb a) ++ .free :: T) :
    T.count .free + 1 = ell x := by
  have hT := good_tail x hn r (dk (bb a)) T (good_dk _ (dyck_bb a)) hs
  have hgood := good_append _ _ (good_dk _ (dyck_bb a)) ((good_free_cons _).mpr hT)
  have hid := free_length_identity (dk (bb a) ++ .free :: T)
  rw [hgood.tot,add_zero,← hs] at hid
  have hcount := congrArg (List.count Sym.free) hs
  have hr := (List.rotate_perm (sym x) r).count_eq Sym.free
  have hdk : (dk (bb a)).count .free = 0 := List.count_eq_zero.mpr (free_not_mem_dk _)
  simp only [List.count_append,List.count_cons,hdk,beq_self_eq_true,ite_true,Nat.zero_add] at hcount
  simp only [List.length_rotate,sym_length,ones_rotate,ones_sym,hr] at hid
  rw [hr] at hcount
  unfold ell
  omega

end MMN.Disj
