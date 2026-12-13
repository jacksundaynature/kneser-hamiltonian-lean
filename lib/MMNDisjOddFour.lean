import MMNDisjOddPairs

/-! Rule 4 is separated by its initial free run and the total number of free symbols. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem free_prefix_le (m d : ℕ) (X Y : List Sym) (hy : Y.head? = some .one)
    (he : F m ++ X = F d ++ Y) : m ≤ d := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    cases d with
    | zero =>
      have hh := congrArg List.head? he
      simp [F,List.replicate_succ,hy] at hh
    | succ d =>
      have hh : F m ++ X = F d ++ Y := by simpa [F,List.replicate_succ] using he
      have := ih d hh
      omega

theorem four_excludes_tail {p : Fin n} {x : Finset (Fin n)}
    {r a c a' d : ℕ} {u w : List Bool} {t T : List Sym}
    (hn : 2*x.card+3 ≤ n) (h4 : pat4 p x r a c t)
    (hH : Hill x p u a' (Tail d w T)) (hw : Dp w)
    (hac : a' = 1 ∨ d ≤ 1) : False := by
  obtain ⟨ha,he⟩ := (hill4 h4).unique hH
  have hm : c+2 ≤ d := by
    apply free_prefix_le (c+2) d t (dk w ++ .free :: (T ++ dk u))
      (by rw [List.head?_append,dk_head_one w hw]; rfl)
    simpa only [dk_nil,List.append_nil,tail_append,Tail,F,← List.replicate_add,
      Nat.add_comm 2 c,List.append_assoc,List.cons_append] using he
  have ha1 : a = 1 := by omega
  have hc := h4.2.2.2.2.2.2.2
  have hce : c = ell x - 3 := by omega
  have hf := free_count_of_hill (by omega : 2*x.card < n) dyck_nil (hill4 h4)
  obtain ⟨s,j,hj,hs,hp⟩ := hH
  have hc := congrArg (List.count Sym.free) hs
  have hcrot := (List.rotate_perm (sym x) s).count_eq Sym.free
  have cz (v : List Bool) : (dk v).count .free = 0 := List.count_eq_zero.mpr (free_not_mem_dk v)
  rw [hcrot,hf] at hc
  simp only [Tail,List.count_append,List.count_cons,cz,F,List.count_replicate_self,
    beq_self_eq_true,ite_true,Nat.zero_add,Nat.add_zero] at hc
  have hell : 3 ≤ ell x := by unfold ell; omega
  omega

theorem not_pat4_pat5 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h4 : Pat 4 p x) (h5 : Pat 5 p x) : False := by
  obtain ⟨r,a,c,t,h4⟩ := h4
  obtain ⟨s,u,a',d,w,T,h5⟩ := h5
  exact four_excludes_tail hn h4 (hill5 h5) h5.2.2.2.2.2.1 h5.2.2.2.2.2.2.2.2.2.1

theorem not_pat4_pat6 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h4 : Pat 4 p x) (h6 : Pat 6 p x) : False := by
  obtain ⟨r,a,c,t,h4⟩ := h4
  obtain ⟨s,b,w,T,h6⟩ := h6
  exact four_excludes_tail hn h4 (hill6 h6) h6.2.2.2.2.1 (Or.inl rfl)

theorem not_pat4_pat7 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h4 : Pat 4 p x) (h7 : Pat 7 p x) : False := by
  obtain ⟨r,a,c,t,h4⟩ := h4
  obtain ⟨s,d,b,e,w,T,h7⟩ := h7
  have hb : 0 < b := by
    rw [h7.2.2.2.2.2.1]; exact vv2_pos x (by omega) h7.2.2.2.2.1
  exact four_excludes_tail hn h4 (hill7 h7) (bb_dp b hb) (Or.inl rfl)

theorem not_pat4_pat8 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h4 : Pat 4 p x) (h8 : Pat 8 p x) : False := by
  obtain ⟨r,a,c,t,h4⟩ := h4
  obtain ⟨s,u,d,b,e,h8⟩ := h8
  exact four_excludes_tail hn h4 (hill8 h8) (bb_dp b h8.2.2.1) (Or.inl rfl)

theorem not_pat4_pat9 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h4 : Pat 4 p x) (h9 : Pat 9 p x) : False := by
  obtain ⟨r,a,c,t,h4⟩ := h4
  obtain ⟨s,u,d,e,h9⟩ := h9
  exact four_excludes_tail hn h4 (hill9 h9) (bb_dp 1 (by omega)) (Or.inl rfl)

theorem dom_odd_proved (i j : ℕ) (p : Fin n) (x : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (hi4 : 4 ≤ i) (hj4 : 4 ≤ j)
    (hi : Pat i p x) (hj : Pat j p x) : i = j := by
  have hi9 := (pat_index i p x hi).2
  have hj9 := (pat_index j p x hj).2
  wlog hij : i < j
  · by_cases he : i = j
    · exact he
    · exact (this j i p x hn hj4 hi4 hj hi hj9 hi9 (by omega)).symm
  exfalso
  interval_cases i <;> interval_cases j <;> try omega
  all_goals first
    | exact not_pat4_pat5 p x hn hi hj
    | exact not_pat4_pat6 p x hn hi hj
    | exact not_pat4_pat7 p x hn hi hj
    | exact not_pat4_pat8 p x hn hi hj
    | exact not_pat4_pat9 p x hn hi hj
    | exact not_pat5_pat6 p x hi hj
    | exact not_pat5_pat7 p x hn hi hj
    | exact not_pat5_pat8 p x hi hj
    | exact not_pat5_pat9 p x hn hi hj
    | exact not_pat6_pat7 p x hn hi hj
    | exact not_pat6_pat8 p x hn hi hj
    | exact not_pat6_pat9 p x hn hi hj
    | exact not_pat7_pat8 p x hn hi hj
    | exact not_pat7_pat9 p x hn hi hj
    | exact not_pat8_pat9 p x hi hj

end MMN.Disj
#print axioms MMN.Disj.dom_odd_proved
