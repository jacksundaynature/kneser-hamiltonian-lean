import MMNDisjImageLocal

/-! Pairwise separation of the images of rules 6--9. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem not_image7_image9 (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2*x.card+3  ≤  n) (h : MMN.Rules.Rel 7 v p x y)
    (h' : MMN.Rules.Rel 9 v' p x' y) : False := by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ := h
  obtain ⟨r',u,c',e',hx',hy'⟩ := h'
  have hh := rotate_at_hit y p r [] (img7 c b e w t) (by simpa using hy) hx.2.2.1
  have hh' := rotate_at_hit y p r' (dk u)
    (.free :: .free :: (F c' ++ [.one,.zero,.free] ++ [.one,.zero] ++ F e' ++ [.free]))
    (by simpa [img9,List.append_assoc] using hy') (by simpa [dk_length] using hx'.2.2.2.1)
  have hs : (sym y).rotate p.val = F (c+3) ++ (dk (bb b) ++ F e ++ .one :: (dk w ++ .zero :: t)) := by
    simp only [img7,List.append_nil,List.append_assoc,List.cons_append,List.nil_append,F_cons_append] at hh
    simpa only [dk_bb,F,List.replicate_succ,List.append_assoc,List.cons_append] using hh
  have hs' : (sym y).rotate p.val = F (c'+2) ++
      (dk (bb 1) ++ .free :: (dk (bb 1) ++ F e' ++ .free :: dk u)) := by
    simpa only [show dk (bb 1) = [.one,.zero] by rfl,F,List.replicate_succ,
      List.append_assoc,List.cons_append,List.nil_append] using hh'
  have hb : 0<b := by rw [hx.2.2.2.2.2.1]; exact vv2_pos x (by omega) hx.2.2.2.2.1
  have head (D : List Bool) (hD : Dp D) (T : List Sym) :
      (dk D ++ T).head? = some .one := by rw [List.head?_append,dk_head_one D hD]; rfl
  obtain ⟨_,hM⟩ := free_run_unique (c+3) (c'+2) _ _
    (by simpa only [List.append_assoc] using head (bb b) (bb_dp b hb) _)
    (head (bb 1) (bb_dp 1 (by omega)) _) (hs.symm.trans hs')
  obtain ⟨_,hT⟩ := mountain_run_unique b 1 _ _ hb (by omega)
    (by simpa only [List.append_assoc] using hM)
  have hT' : F e ++ (.one :: (dk w ++ .zero :: t)) =
      F 1 ++ (.one :: .zero :: .free :: (F e' ++ dk u)) := by
    simpa only [show dk (bb 1) = [.one,.zero] by rfl,show F 1 = [.free] by rfl,
      List.append_assoc,List.cons_append,List.nil_append,F_cons_append] using hT
  obtain ⟨_,hW⟩ := free_run_unique e 1 _ _ rfl rfl hT'
  have hhead := congrArg (fun L : List Sym => L.tail.head?) hW
  have hw := dk_head_one w hx.2.2.2.1
  simp [List.head?_append,hw] at hhead

theorem image_high_disjoint (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2*x.card+3  ≤  n) (hn' : 2*x'.card+3  ≤  n) (hi : 6 ≤ i) (hj : 6 ≤ j)
    (h : MMN.Rules.Rel i v p x y) (h' : MMN.Rules.Rel j v' p x' y) : i=j := by
  have hi9 := (pat_index i p x (rel_pat i v p x y h)).2
  have hj9 := (pat_index j p x' (rel_pat j v' p x' y h')).2
  wlog hij : i<j
  · by_cases he : i=j
    · exact he
    · exact (this j i v' v p x' x y hn' hn hj hi h' h hj9 hi9 (by omega)).symm
  exfalso
  interval_cases i <;> interval_cases j <;> try omega
  · obtain ⟨T,ht⟩ := image6_display v p x y h
    obtain ⟨T',ht'⟩ := image7_display v' p x' y h'
    have := ht.symm.trans ht'; simp at this
  · obtain ⟨T,ht⟩ := image6_display v p x y h
    obtain ⟨T',ht'⟩ := image8_display v' p x' y h'
    have := ht.symm.trans ht'; simp at this
  · obtain ⟨T,ht⟩ := image6_display v p x y h
    obtain ⟨T',ht'⟩ := image9_display v' p x' y h'
    have := ht.symm.trans ht'; simp at this
  · obtain ⟨T,ht⟩ := image7_display v p x y h
    obtain ⟨T',ht'⟩ := image8_display v' p x' y h'
    have := ht.symm.trans ht'; simp at this
  · exact not_image7_image9 v v' p x x' y hn h h'
  · obtain ⟨T,ht⟩ := image8_display v p x y h
    obtain ⟨T',ht'⟩ := image9_display v' p x' y h'
    have := ht.symm.trans ht'; simp at this

end MMN.Disj
#print axioms MMN.Disj.image_high_disjoint
