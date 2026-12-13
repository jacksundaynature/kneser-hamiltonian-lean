import MMNDisjCoverage

/-! Local image obstructions: the images of rules 6--9 meet no domain. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem rotate_at_hit (x : Finset (Fin n)) (p : Fin n) (r : ℕ) (A B : List Sym)
    (hs : (sym x).rotate r = A ++ B) (hp : hits p r A.length (A.length+1)) :
    (sym x).rotate p.val = B ++ A := by
  obtain ⟨j,hj0,hj,hp⟩ := hp
  have he : j=A.length := by omega
  subst j
  have hh := rotate_after_prefix x r A B hs
  have hpv := congrArg Fin.val hp
  simp only [Fin.val_natCast] at hpv
  rwa [hpv] at hh

theorem symbol_at_rotation_head (x : Finset (Fin n)) (p : Fin n) (s : Sym) (T : List Sym)
    (hs : (sym x).rotate p.val = s::T) : symAt x p = s := by
  have hh := symbol_get x p.val _ hs 0 (by simp)
  simpa using hh

theorem domain_one_hill (i : ℕ) (p : Fin n) (x : Finset (Fin n))
    (h : Pat i p x) (hs : symAt x p = .one) :
    ∃ u a B, a%2=1 ∧ Hill x p u a B := by
  obtain ⟨hi,hi9⟩ := pat_index i p x h
  have hsym := pat_symbol i p x h
  interval_cases i
  · simp [hs] at hsym
  · simp [hs] at hsym
  · simp [hs] at hsym
  · obtain ⟨r,a,c,t,h⟩ := h
    exact ⟨[],a,_,h.2.2.2.2.2.2.1,hill4 h⟩
  · obtain ⟨r,u,a,c,w,t,h⟩ := h
    exact ⟨u,a,_,h.2.2.2.2.2.2.2.2.1,hill5 h⟩
  · obtain ⟨r,b,w,t,h⟩ := h
    exact ⟨bb b,1,_,rfl,hill6 h⟩
  · obtain ⟨r,c,b,e,w,t,h⟩ := h
    exact ⟨[],1,_,rfl,hill7 h⟩
  · obtain ⟨r,u,c,b,e,h⟩ := h
    exact ⟨u,1,_,rfl,hill8 h⟩
  · obtain ⟨r,u,c,e,h⟩ := h
    exact ⟨u,1,_,rfl,hill9 h⟩

theorem no_pat_free_free (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (B : List Sym)
    (hs : (sym x).rotate p.val = .free :: .free :: B) : ¬ Pat i p x := by
  intro h
  have hfree := symbol_at_rotation_head x p .free _ hs
  have hsym := pat_symbol i p x h
  have hi : i=1 := by
    by_contra hi
    simp only [hi,ite_false] at hsym
    split_ifs at hsym <;> rw [hfree] at hsym <;> cases hsym
  subst i
  obtain ⟨r,u,hr,hu,hs1,hp⟩ := h
  have hh := rotate_at_hit x p r (dk u) (.free :: .one :: .zero :: F (ell x-1))
    (by simpa [List.append_assoc] using hs1) (by simpa [dk_length] using hp)
  have he := congrArg (fun L : List Sym => L.tail.head?) (hh.symm.trans hs)
  simp at he

theorem no_pat_one_zero_one (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (B : List Sym)
    (hs : (sym x).rotate p.val = .one :: .zero :: .one :: B) : ¬ Pat i p x := by
  intro h
  obtain ⟨u,a,T,ha,hH⟩ := domain_one_hill i p x h (symbol_at_rotation_head x p .one _ hs)
  obtain ⟨r,j,hj,hr,hp⟩ := hH
  have hh := rotate_marked_hill x p r a j (dk u) T hj hr (by simpa [dk_length] using hp)
  have hz : Z a = .zero :: Z (a-1) := by
    conv_lhs => rw [show a=(a-1)+1 by omega]
    simp [Z,List.replicate_succ]
  have he : O (a-j) ++ .zero :: (Z (a-1) ++ .free :: (T ++ dk u ++ O j)) =
      O 1 ++ .zero :: .one :: B := by
    simpa [hz,O,List.append_assoc] using hh.symm.trans hs
  obtain ⟨_,he⟩ := one_run_unique (a-j) 1 _ _ he
  have hhead := congrArg List.head? he
  cases hd : a-1 with
  | zero => simp [hd,Z] at hhead
  | succ d => simp [hd,Z,List.replicate_succ] at hhead

theorem no_pat_one_zero_zero_free (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (B : List Sym)
    (hs : (sym x).rotate p.val = .one :: .zero :: .zero :: .free :: B) : ¬ Pat i p x := by
  intro h
  obtain ⟨u,a,T,ha,hH⟩ := domain_one_hill i p x h (symbol_at_rotation_head x p .one _ hs)
  obtain ⟨r,j,hj,hr,hp⟩ := hH
  have hh := rotate_marked_hill x p r a j (dk u) T hj hr (by simpa [dk_length] using hp)
  have hz : Z a = .zero :: Z (a-1) := by
    conv_lhs => rw [show a=(a-1)+1 by omega]
    simp [Z,List.replicate_succ]
  have he : O (a-j) ++ .zero :: (Z (a-1) ++ .free :: (T ++ dk u ++ O j)) =
      O 1 ++ .zero :: (Z 1 ++ .free :: B) := by
    simpa only [hz,show O 1 = [Sym.one] by rfl,show Z 1 = [Sym.zero] by rfl,
      List.append_assoc,List.cons_append,List.nil_append] using hh.symm.trans hs
  obtain ⟨_,he⟩ := one_run_unique (a-j) 1 _ _ he
  have he' := (zero_run_unique (a-1) 1 _ _ he).1
  omega

theorem image6_display (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 6 v p x y) : ∃ T, (sym y).rotate p.val = .one :: .zero :: .one :: T := by
  obtain ⟨r,b,w,t,hx,hy⟩ := h
  let A := [.free] ++ O (b-1) ++ Z (b-1) ++ [.free]
  have hA : A.length=2*b := by simp [A,O,Z]; have := hx.2.1; omega
  have hh := rotate_at_hit y p r A (.one :: .zero :: .one :: (dk w ++ .zero :: t))
    (by simpa [A,img6,List.append_assoc] using hy) (by rw [hA]; exact hx.2.2.2.1)
  exact ⟨_,by simpa using hh⟩

theorem image7_display (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 7 v p x y) : ∃ T, (sym y).rotate p.val = .free :: .free :: T := by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ := h
  have hh := rotate_at_hit y p r [] (img7 c b e w t) (by simpa using hy) hx.2.2.1
  exact ⟨_,by simpa [img7,List.append_assoc] using hh⟩

theorem image8_display (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 8 v p x y) : ∃ T, (sym y).rotate p.val = .one :: .zero :: .zero :: .free :: T := by
  obtain ⟨r,u,c,b,e,hx,hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.one :: .zero :: .zero :: .free :: (F c ++ O (b-1) ++ Z (b-1) ++ [.free] ++ F e ++ [.one]))
    (by simpa [img8,List.append_assoc,F_cons_append] using hy)
    (by simpa [dk_length] using hx.2.2.2.2.1)
  exact ⟨_,by simpa [List.append_assoc] using hh⟩

theorem image9_display (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 9 v p x y) : ∃ T, (sym y).rotate p.val = .free :: .free :: T := by
  obtain ⟨r,u,c,e,hx,hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.free :: .free :: (F c ++ [.one,.zero,.free] ++ [.one,.zero] ++ F e ++ [.free]))
    (by simpa [img9,List.append_assoc] using hy)
    (by simpa [dk_length] using hx.2.2.2.1)
  exact ⟨_,by simpa [List.append_assoc] using hh⟩

theorem image6_not_dom (j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 6 v p x y) : ¬ Pat j p y := by
  obtain ⟨r,b,w,t,hx,hy⟩ := h
  let A := [.free] ++ O (b-1) ++ Z (b-1) ++ [.free]
  have hA : A.length=2*b := by simp [A,O,Z]; have := hx.2.1; omega
  have hh := rotate_at_hit y p r A (.one :: .zero :: .one :: (dk w ++ .zero :: t))
    (by simpa [A,img6,List.append_assoc] using hy) (by rw [hA]; exact hx.2.2.2.1)
  exact no_pat_one_zero_one j p y _ (by simpa using hh)

theorem image7_not_dom (j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 7 v p x y) : ¬ Pat j p y := by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ := h
  have hh := rotate_at_hit y p r [] (img7 c b e w t) (by simpa using hy) hx.2.2.1
  exact no_pat_free_free j p y _ (by simpa [img7,List.append_assoc] using hh)

theorem image8_not_dom (j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 8 v p x y) : ¬ Pat j p y := by
  obtain ⟨r,u,c,b,e,hx,hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.one :: .zero :: .zero :: .free :: (F c ++ O (b-1) ++ Z (b-1) ++ [.free] ++ F e ++ [.one]))
    (by simpa [img8,List.append_assoc,F_cons_append] using hy)
    (by simpa [dk_length] using hx.2.2.2.2.1)
  exact no_pat_one_zero_zero_free j p y _ (by simpa [List.append_assoc] using hh)

theorem image9_not_dom (j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 9 v p x y) : ¬ Pat j p y := by
  obtain ⟨r,u,c,e,hx,hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.free :: .free :: (F c ++ [.one,.zero,.free] ++ [.one,.zero] ++ F e ++ [.free]))
    (by simpa [img9,List.append_assoc] using hy)
    (by simpa [dk_length] using hx.2.2.2.1)
  exact no_pat_free_free j p y _ (by simpa [List.append_assoc] using hh)

end MMN.Disj
