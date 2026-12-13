import MMNDisjGrammar

/-! Rotation and counting tools for constructive domain coverage. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem F_add (c d : ℕ) : F (c+d) = F c ++ F d := by simp only [F,List.replicate_add]

theorem F_three (c : ℕ) (hc : 2 ≤ c) : .free :: F c = F 3 ++ F (c-2) := by
  rw [← F_add]
  simp only [F,show 3+(c-2)=c+1 by omega,List.replicate_succ]

theorem cover_long_free (p : Fin n) (x : Finset (Fin n)) (r a c j : ℕ) (T : List Sym)
    (hr : r < n) (ha : 1 ≤ a) (hc : 2 ≤ c) (hj : j < a)
    (hs : (sym x).rotate r = dk (bb a) ++ .free :: (F c ++ T))
    (hp : ((r + (if a%2=0 then a else 0) + j : ℕ) : Fin n) = p)
    (hnu : 2 ≤ nuV x) (hav : a = vv x 1)
    (hside : a%2 ≠ 0 → 3 ≤ a ∨ c-2 = ell x-3) : ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i p x := by
  have hs' : (sym x).rotate r = dk (bb a) ++ F 3 ++ (F (c-2) ++ T) := by
    simpa only [← List.cons_append,F_three c hc,List.append_assoc] using hs
  by_cases heven : a%2=0
  · refine ⟨2,by omega,by omega,r,a,F (c-2) ++ T,hr,ha,?_,?_,hnu,hav,heven⟩
    · simpa [dk_bb_pos a ha,List.append_assoc] using hs'
    · exact ⟨a+j,by omega,by omega,by simpa [heven,Nat.add_assoc] using hp⟩
  · refine ⟨4,by omega,by omega,r,a,c-2,T,hr,ha,?_,?_,hnu,hav,by omega,hside heven⟩
    · simpa [dk_bb_pos a ha,List.append_assoc] using hs'
    · exact ⟨j,by omega,hj,by simpa [heven] using hp⟩

theorem present_suffix (x : Finset (Fin n)) (p : Fin n) (r a j : ℕ)
    (u : List Bool) (T : List Sym) (hj : j<a)
    (hs : (sym x).rotate r = dk (bb a) ++ .free :: (T ++ dk u))
    (hp : ((r+j : ℕ) : Fin n) = p) :
    ∃ s, s<n ∧ (sym x).rotate s = dk u ++ dk (bb a) ++ .free :: T ∧
      hits p s u.length (u.length+a) := by
  let A := dk (bb a) ++ .free :: T
  have hs' : (sym x).rotate r = A ++ dk u := by simpa [A,List.append_assoc] using hs
  have hr := rotate_after_prefix x r A (dk u) hs'
  have hl : A.length + u.length = n := by
    have := congrArg List.length hs'
    simpa only [List.length_rotate,sym_length,List.length_append,dk_length] using this.symm
  refine ⟨(r+A.length)%n,Nat.mod_lt _ (Nat.pos_of_neZero n),?_,u.length+j,by omega,by omega,?_⟩
  · simpa [A,List.append_assoc] using hr
  · rw [Nat.cast_add,fin_cast_mod,Nat.cast_add,Nat.cast_add]
    have hz : (A.length : Fin n) + (u.length : Fin n) = 0 := by rw [← Nat.cast_add,hl]; simp
    calc
      (r : Fin n) + (A.length : Fin n) + ((u.length : Fin n) + (j : Fin n)) =
          (r : Fin n) + ((A.length : Fin n) + (u.length : Fin n)) + (j : Fin n) := by ring
      _ = p := by rw [hz,add_zero,← Nat.cast_add]; exact hp

theorem two_hills_nu (x : Finset (Fin n)) (r a b c e : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : (sym x).rotate r = dk (bb a) ++ .free :: (F c ++ dk (bb b) ++ F e)) : nuV x = 2 := by
  have h1 := good_dk (bb a) (dyck_bb a)
  have h2 := good_append _ _ h1 good_free
  have h3 := good_append _ _ h2 (good_F c)
  have h4 := good_append _ _ h3 (good_dk (bb b) (dyck_bb b))
  have h5 := good_append _ _ h4 (good_F e)
  have hs' : (sym x).rotate r = dk (bb a) ++ [.free] ++ F c ++ dk (bb b) ++ F e := by
    simpa [List.append_assoc] using hs
  have hQ (s : ℕ) : Q s (MMN.word x) = (a-s)+(b-s) := by
    rw [Q_of_symbols x r _ hs' h5 (by simp)]
    rw [SQ_append _ _ _ h4,SQ_append _ _ _ h3,SQ_append _ _ _ h2,SQ_append _ _ _ h1]
    simp
  change Q 0 (MMN.word x) - Q 1 (MMN.word x) = 2
  rw [hQ,hQ]; omega

end MMN.Disj
