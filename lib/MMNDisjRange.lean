import MMNDisjCounts

/-! The single-block range, including the rule-5 image case. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem nu_sBlock (k m : ℕ) (hk : 1 ≤ k) (hn : k < n) :
    nuV (MMN.sBlock n k m) = 1 := by
  have he : MMN.sBlock n k (m % n) = MMN.sBlock n k m := by
    unfold MMN.sBlock
    congr 1
    funext t
    rw [Nat.cast_add, Nat.cast_add, fin_cast_mod]
  have hh := MMN.Top.first_gap_sBlock hk hn (m : Fin n)
  simpa only [Fin.val_natCast, he, nuV, gap] using hh

/-- Membership with a nonmember immediately before it identifies the start of a cyclic interval. -/
theorem first_sBlock (k m : ℕ) (q : Fin n)
    (hq : q ∈ MMN.sBlock n k m) (hprev : q-1 ∉ MMN.sBlock n k m) : q = (m : Fin n) := by
  obtain ⟨t,ht,hq⟩ := Finset.mem_image.mp hq
  have ht' := Finset.mem_range.mp ht
  by_cases h0 : t = 0
  · simpa only [h0,Nat.add_zero] using hq.symm
  apply False.elim
  apply hprev
  apply Finset.mem_image.mpr
  refine ⟨t-1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [← hq, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ t)]
  ring

/-- A displayed free-one boundary determines the starting index of a single-block vertex. -/
theorem rotation_start (k m r : ℕ) (A B : List Sym)
    (hs : (sym (MMN.sBlock n k m)).rotate r = A ++ [.free,.one] ++ B) :
    ((r+A.length+1 : ℕ) : Fin n) = (m : Fin n) := by
  apply first_sBlock
  · apply (symAt_one _ _).mp
    apply marked_replicate _ _ r 1 (A ++ [.free]) B .one
    · simpa [List.append_assoc] using hs
    · refine ⟨A.length+1, by simp, by simp, rfl⟩
  · have hpos : ((r+A.length+1 : ℕ) : Fin n) - 1 = ((r+A.length : ℕ) : Fin n) := by
      push_cast; ring
    rw [hpos]
    apply (symAt_free _ _).mp ?_ |>.1
    apply marked_replicate _ _ r 1 A (.one :: B) .free
    · simpa [List.append_assoc] using hs
    · exact ⟨A.length, le_rfl, by omega, rfl⟩

theorem ones_length_height (L : List Sym) :
    2 * (ones L : ℤ) ≤ (L.length : ℤ) + sh L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases a <;> simp [ones_cons, sh_cons] <;> push_cast <;> omega

theorem good_ones_length (L : List Sym) (h : Good L) : 2 * ones L ≤ L.length := by
  have hh := ones_length_height L
  rw [h.tot, add_zero] at hh
  exact_mod_cast hh

/-- For rule 5 with donor 1 and empty left prefix, two free separators bound c. -/
theorem five_free_bound (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (r c : ℕ) (w : List Bool) (t : List Sym) (hx : pat5 p x r [] 1 c w t) : c+2 ≤ ell x := by
  have ht := (source5 p x hn r [] 1 c w t hx).1
  obtain ⟨_,_,_,hs,_,hw,_⟩ := hx
  have hs' : (sym x).rotate r = [.one,.zero] ++ F c ++ [.free] ++ dk w ++ [.free] ++ t := by
    simpa [O,Z,dk] using hs
  have hl := congrArg List.length hs'
  have hc := congrArg ones hs'
  have hwlen := good_ones_length (dk w) (good_dk w hw.1)
  have htlen := good_ones_length t ht
  simp only [List.length_append, List.length_cons, List.length_nil, F, List.length_replicate,
    List.length_rotate, sym_length] at hl
  simp only [ones_rotate, ones_sym, ones_append, ones_cons, ones_F, ones_nil,
    ite_true, show Sym.zero ≠ Sym.one by decide, show Sym.free ≠ Sym.one by decide,
    ite_false, Nat.zero_add, Nat.add_zero] at hc
  unfold ell
  omega

theorem image1_range (k m : ℕ) (hn : 2*k+3 ≤ n) (p : Fin n) (x : Finset (Fin n))
    (hcard : x.card = k) (r : ℕ) (u : List Bool) (hx : pat1 p x r u)
    (hy : (sym (MMN.sBlock n k m)).rotate r = img1 x u) :
    ∃ j < n-2*k, ((p.val+2+j : ℕ) : Fin n) = (m : Fin n) := by
  have he : 3 ≤ ell x := by unfold ell; omega
  have hfree : F (ell x - 1) ++ [.free] = .free :: .free :: F (ell x - 2) := by
    rw [F_snoc]
    congr 1
    unfold F
    rw [show ell x-1 = (ell x-2)+1 by omega, List.replicate_succ]
  let A := dk u ++ [.zero] ++ F (ell x-1)
  have hi : img1 x u = A ++ [.free,.one] ++ [] := by
    dsimp only [A,img1]
    have hh := congrArg (fun L => dk u ++ [.zero] ++ L ++ [.one]) hfree
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using hh.symm
  have hs := rotation_start k m r A [] (hy.trans hi)
  have hl : A.length = u.length + ell x := by simp [A,dk,F]; omega
  rw [hl] at hs
  obtain ⟨j,hj0,hj,hp⟩ := hx.2.2.2
  have hj' : j = u.length := by omega
  subst j
  refine ⟨ell x-1, by unfold ell; omega, ?_⟩
  calc
    ((p.val+2+(ell x-1) : ℕ) : Fin n) = p + ((ell x+1 : ℕ) : Fin n) := by
      rw [show p.val+2+(ell x-1) = p.val+(ell x+1) by omega,
        Nat.cast_add,Fin.cast_val_eq_self]
    _ = ((r+u.length+ell x+1 : ℕ) : Fin n) := by rw [← hp]; push_cast; ring
    _ = (m : Fin n) := by simpa only [Nat.add_assoc] using hs

theorem image5_range (k m : ℕ) (hn : 2*k+3 ≤ n) (p : Fin n) (x : Finset (Fin n))
    (hcard : x.card = k) (r c : ℕ) (w : List Bool) (t : List Sym)
    (hx : pat5 p x r [] 1 c w t)
    (hy : (sym (MMN.sBlock n k m)).rotate r = img5 [] 1 c w t) :
    ∃ j < n-2*k, ((p.val+2+j : ℕ) : Fin n) = (m : Fin n) := by
  have hn' : 2*x.card+3 ≤ n := by omega
  have hc := five_free_bound p x hn' r c w t hx
  have hfree : F (c+1) ++ [.free] = .free :: .free :: F c := by
    rw [F_snoc]
    simp [F,List.replicate_succ]
  have hi : img5 [] 1 c w t = F (c+1) ++ [.free,.one] ++ (dk w ++ [.zero] ++ t) := by
    have hh := congrArg (fun L => L ++ [.one] ++ dk w ++ [.zero] ++ t) hfree
    simpa [img5,dk,O,Z,List.append_assoc] using hh.symm
  have hs := rotation_start k m r (F (c+1)) (dk w ++ [.zero] ++ t) (hy.trans hi)
  simp only [F,List.length_replicate] at hs
  obtain ⟨j,hj0,hj,hp⟩ := hx.2.2.2.2.1
  have hj' : j = 0 := by simp only [List.length_nil, Nat.zero_add] at hj; omega
  subst j
  simp only [Nat.add_zero] at hp
  refine ⟨c, by unfold ell at hc; omega, ?_⟩
  calc
    ((p.val+2+c : ℕ) : Fin n) = p + ((c+2 : ℕ) : Fin n) := by
      rw [Nat.cast_add,Nat.cast_add,Fin.cast_val_eq_self]; push_cast; ring
    _ = ((r+(c+1)+1 : ℕ) : Fin n) := by rw [← hp]; push_cast; ring
    _ = (m : Fin n) := hs

/-- T10.4 proved from first-deletion bounds and the two possible image shapes. -/
theorem sBlock_range_proved (k m : ℕ) (hk : 1 ≤ k) (hn : 2*k+3 ≤ n) (p : Fin n)
    (h : (∃ i, Pat i p (MMN.sBlock n k m)) ∨
      ∃ i v x, x.card = k ∧ MMN.Rules.Rel i v p x (MMN.sBlock n k m)) :
    ∃ j < n-2*k, ((p.val+2+j : ℕ) : Fin n) = (m : Fin n) := by
  have hs := nu_sBlock (n := n) k m hk (by omega)
  rcases h with ⟨i,hi⟩ | ⟨i,v,x,hcard,hrel⟩
  · have hh := domain_nu i p (MMN.sBlock n k m)
      (by rw [MMN.card_sBlock _ (by omega)]; exact hn) hi
    omega
  · have hn' : 2*x.card+3 ≤ n := by omega
    rcases single_image_rule i v p x _ hn' hrel hs with rfl | rfl
    · obtain ⟨r,u,hx,hy⟩ := hrel
      exact image1_range k m hn p x hcard r u hx hy
    · obtain ⟨r,u,a,c,w,t,hx,hy⟩ := hrel
      obtain ⟨rfl,rfl⟩ := single_image5 p x _ hn' r u a c w t hx hy hs
      exact image5_range k m hn p x hcard r c w t hx hy

end MMN.Disj

#print axioms MMN.Disj.sBlock_range_proved
