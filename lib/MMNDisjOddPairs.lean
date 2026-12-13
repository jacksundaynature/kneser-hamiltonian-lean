import MMNDisjOddCounts

/-! Separating rules 5--9 by their canonical marked-mountain tails. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem bb_dp (b : ℕ) (hb : 0 < b) : Dp (bb b) :=
  ⟨dyck_bb b, by simp only [ne_eq,bb_eq_nil]; omega⟩

theorem not_pat5_pat6 (p : Fin n) (x : Finset (Fin n))
    (h5 : Pat 5 p x) (h6 : Pat 6 p x) : False := by
  obtain ⟨r,u,a,c,w,t,h5⟩ := h5
  obtain ⟨s,b,v,T,h6⟩ := h6
  obtain ⟨ha,he⟩ := (hill5 h5).unique (hill6 h6)
  have hlast := terminal_dk_unique u (bb b) _ _
    (tail_last c w t h5.2.2.2.2.2.2.1)
    (tail_last 0 v T h6.2.2.2.2.2.1) he
  obtain ⟨hc,_,_⟩ := tail_unique c 0 w v (t ++ dk u) (T ++ dk (bb b))
    h5.2.2.2.2.2.1 h6.2.2.2.2.1 (by simpa only [tail_append] using he)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hex,_⟩ := h5
  obtain ⟨_,_,_,_,_,_,hv,hb⟩ := h6
  exact hex ⟨ha,hc,hv,hlast.trans (congrArg bb hb)⟩

theorem five_excludes_tail {p : Fin n} {x : Finset (Fin n)}
    {r a c d b : ℕ} {u w U : List Bool} {t T : List Sym}
    (h5 : pat5 p x r u a c w t) (hH : Hill x p U 1 (Tail d (bb b) T))
    (hb : 0 < b) (hv : V23 x) (hbv : b = vv x 2) (hbc : 2 ≤ b ∨ 1 ≤ d) : False := by
  obtain ⟨ha,he⟩ := (hill5 h5).unique hH
  obtain ⟨hc,hw,_⟩ := tail_unique c d w (bb b) (t ++ dk u) (T ++ dk U)
    h5.2.2.2.2.2.1 (bb_dp b hb) (by simpa only [tail_append] using he)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hex⟩ := h5
  rcases hex with hex | ⟨hc0,hw1⟩
  · exact hex ⟨ha,hv,hw.trans (congrArg bb hbv)⟩
  · have hl := congrArg List.length (hw.symm.trans hw1)
    simp only [bb,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at hl
    omega

theorem not_pat5_pat7 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h5 : Pat 5 p x) (h7 : Pat 7 p x) : False := by
  obtain ⟨r,u,a,c,w,t,h5⟩ := h5
  obtain ⟨s,d,b,e,v,T,h7⟩ := h7
  have hh := hill7 h7
  obtain ⟨_,_,_,_,hv,hb,hbc⟩ := h7
  exact five_excludes_tail h5 hh (by rw [hb]; exact vv2_pos x (by omega) hv) hv hb hbc

theorem not_pat5_pat8 (p : Fin n) (x : Finset (Fin n))
    (h5 : Pat 5 p x) (h8 : Pat 8 p x) : False := by
  obtain ⟨r,u,a,c,w,t,h5⟩ := h5
  obtain ⟨s,U,d,b,e,h8⟩ := h8
  have hh := hill8 h8
  obtain ⟨_,_,hb,_,_,hv,hbv,hbc⟩ := h8
  exact five_excludes_tail h5 hh (by omega) hv hbv (by omega)

theorem not_pat5_pat9 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h5 : Pat 5 p x) (h9 : Pat 9 p x) : False := by
  obtain ⟨r,u,a,c,w,t,h5⟩ := h5
  obtain ⟨s,U,d,e,h9⟩ := h9
  have hb := pat9_vv2 hn h9
  have hh := hill9 h9
  obtain ⟨_,_,_,_,hnu,hv3⟩ := h9
  exact five_excludes_tail h5 hh (by omega) ⟨hnu,by omega⟩ hb.symm (by omega)

theorem six_excludes_tail {p : Fin n} {x : Finset (Fin n)}
    {r b d b' : ℕ} {w U : List Bool} {t T : List Sym}
    (hn : 2*x.card+3 ≤ n) (h6 : pat6 p x r b w t)
    (hH : Hill x p U 1 (Tail d (bb b') T)) (hb' : 0 < b') (hbb : b' ≤ b) : False := by
  obtain ⟨_,he⟩ := (hill6 h6).unique hH
  obtain ⟨_,hw,_⟩ := tail_unique 0 d w (bb b') (t ++ dk (bb b)) (T ++ dk U)
    h6.2.2.2.2.1 (bb_dp b' hb') (by simpa only [tail_append] using he)
  obtain ⟨ht,hQ⟩ := source6 p x hn r b w t h6
  obtain ⟨_,_,_,_,hwd,_,hv,hbv⟩ := h6
  have hh := height_at_least_third x (by omega) hv b hbv w hwd t ht hQ
  rw [hw,height_bb] at hh
  have := hv.2
  omega

theorem not_pat6_pat7 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h6 : Pat 6 p x) (h7 : Pat 7 p x) : False := by
  obtain ⟨r,b,w,t,h6⟩ := h6
  obtain ⟨s,d,b',e,v,T,h7⟩ := h7
  have hh := hill7 h7
  obtain ⟨_,_,_,_,hv,hb',_⟩ := h7
  exact six_excludes_tail hn h6 hh (by rw [hb']; exact vv2_pos x (by omega) hv)
    (by have hb := h6.2.2.2.2.2.2.2; omega)

theorem not_pat6_pat8 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h6 : Pat 6 p x) (h8 : Pat 8 p x) : False := by
  obtain ⟨r,b,w,t,h6⟩ := h6
  obtain ⟨s,U,d,b',e,h8⟩ := h8
  have hh := hill8 h8
  obtain ⟨_,_,hb',_,_,_,hbv',_⟩ := h8
  exact six_excludes_tail hn h6 hh (by omega)
    (by have hb := h6.2.2.2.2.2.2.2; omega)

theorem not_pat6_pat9 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h6 : Pat 6 p x) (h9 : Pat 9 p x) : False := by
  obtain ⟨r,b,w,t,h6⟩ := h6
  obtain ⟨s,U,d,e,h9⟩ := h9
  exact six_excludes_tail hn h6 (hill9 h9) (by omega) h6.2.1

/-- A second nonempty block cannot equal a free run followed by a terminal Dyck word. -/
theorem tail_ne_free_dk (e e' : ℕ) (w U : List Bool) (t : List Sym)
    (hw : Dp w) (hU : Dp U) : Tail e w t ≠ F e' ++ dk U := by
  intro he
  have head (D : List Bool) (hD : Dp D) (T : List Sym) :
      (dk D ++ T).head? = some .one := by rw [List.head?_append, dk_head_one D hD]; rfl
  obtain ⟨_,he⟩ := free_run_unique e e' (dk w ++ .free :: t) (dk U)
    (head w hw _) (dk_head_one U hU) (by simpa [Tail,List.append_assoc] using he)
  exact free_not_mem_dk U (by rw [← he]; simp)

theorem seven_excludes_terminal {p : Fin n} {x : Finset (Fin n)}
    {r c b e d b' e' : ℕ} {w U : List Bool} {t : List Sym}
    (hn : 2*x.card+3 ≤ n) (h7 : pat7 p x r c b e w t)
    (hH : Hill x p U 1 (Tail d (bb b') (F e')))
    (hb' : 0 < b') (hU : Dp U) : False := by
  obtain ⟨_,he⟩ := (hill7 h7).unique hH
  have hb : 0 < b := by
    rw [h7.2.2.2.2.2.1]; exact vv2_pos x (by omega) h7.2.2.2.2.1
  obtain ⟨_,_,ht⟩ := tail_unique c d (bb b) (bb b') (Tail e w t) (F e' ++ dk U)
    (bb_dp b hb) (bb_dp b' hb') (by simpa only [dk_nil,List.append_nil,tail_append] using he)
  exact tail_ne_free_dk e e' w U t h7.2.2.2.1 hU ht

theorem not_pat7_pat8 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h7 : Pat 7 p x) (h8 : Pat 8 p x) : False := by
  obtain ⟨r,c,b,e,w,t,h7⟩ := h7
  obtain ⟨s,U,d,b',e',h8⟩ := h8
  exact seven_excludes_terminal hn h7 (hill8 h8) (by have := h8.2.2.1; omega) h8.2.1

theorem not_pat7_pat9 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h7 : Pat 7 p x) (h9 : Pat 9 p x) : False := by
  obtain ⟨r,c,b,e,w,t,h7⟩ := h7
  obtain ⟨s,U,d,e',h9⟩ := h9
  exact seven_excludes_terminal hn h7 (hill9 h9) (by omega) h9.2.1

theorem not_pat8_pat9 (p : Fin n) (x : Finset (Fin n))
    (h8 : Pat 8 p x) (h9 : Pat 9 p x) : False := by
  obtain ⟨r,u,c,b,e,h8⟩ := h8
  obtain ⟨s,U,d,e',h9⟩ := h9
  obtain ⟨_,he⟩ := (hill8 h8).unique (hill9 h9)
  have hb := h8.2.2.1
  obtain ⟨hc,hw,_⟩ := tail_unique c (d+2) (bb b) (bb 1) (F e ++ dk u) (F e' ++ dk U)
    (bb_dp b (by omega)) (bb_dp 1 (by omega)) (by simpa only [tail_append] using he)
  have hl := congrArg List.length hw
  simp only [bb,List.length_append,List.length_replicate] at hl
  have hbc := h8.2.2.2.2.2.2.2
  omega

end MMN.Disj
