import MMNStationaryHill

/-! The same argument for the final mountain of any bulge or dent of a base hill. -/
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing

/-- Every child interval ends at a step of its enclosing root. -/
theorem child_endpoint_root (H : List Bool) (hH : IsDyck H) (hne : H ≠ [])
    (u : ℕ) (E : List Bool) (hE : (u,E) ∈ children H) :
    u+E.length ∈ ups H ++ dns H := by
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at hE
  rcases hE with (hE | hE) | hE
  · obtain ⟨⟨l,r⟩,hlr,he⟩ := hE
    cases he
    have hr : r ∈ ups H := List.mem_of_mem_tail (List.of_mem_zip hlr).2
    have hlt := zip_tail_lt (ups_pairwise H) hlr
    have hb := (root_bits H hH).1 r hr
    have he : l+1+(seg H (l+1) r).length = r := by
      rw [length_seg H _ hb.1.le]; omega
    rw [he]
    exact List.mem_append_left _ hr
  · obtain ⟨⟨l,r⟩,hlr,he⟩ := hE
    cases he
    have hr : r ∈ dns H := List.mem_of_mem_tail (List.of_mem_zip hlr).2
    have hlt := zip_tail_lt (dns_pairwise H hH.1) hlr
    have hb := (root_bits H hH).2 r hr
    have he : l+1+((seg H (l+1) r).map not).length = r := by
      rw [List.length_map, length_seg H _ hb.1.le]; omega
    rw [he]
    exact List.mem_append_right _ hr
  · cases hE
    have hpos := maxH_pos hH hne
    have hhead : (dns H).headD 0 = lastDown H (maxH H) := by
      simpa [dns, List.map_reverse] using down_head H hpos
    have hs := lastDown_spec H hH.1 hpos le_rfl
    have he : peak H+((seg H (peak H) ((dns H).headD 0)).map not).length =
        lastDown H (maxH H) := by
      rw [hhead,List.length_map,length_seg H _ hs.2.1.le]; omega
    rw [he]
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨maxH H-1,List.mem_reverse.mpr (List.mem_range.mpr (by omega)),by congr 1; omega⟩

theorem mountain_suffix_root_mem_gammaF (P : List Bool) (hP : IsDyck P)
    (a f : ℕ) (ha : 0 < a) :
    (Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length ∈
      gammaF (f+1) (P++mountain a) := by
  have hh := suffix_hill P (mountain a) hP (mountain_dyck a)
    (by intro he; have := congrArg List.length he; simp at this; omega)
    (by intro t ht hlt; exact mountain_primitive a t ht (by simpa using hlt))
  simpa [(mountain_roots a).1,(mountain_roots a).2] using root_mem_gammaF (f := f) hh

theorem mountain_suffix_maxH (P : List Bool) (hP : IsDyck P) (a : ℕ) :
    a ≤ maxH (P++mountain a) := by
  have hh := hAt_le_maxH (P++mountain a) (t := P.length+a) (by simp; omega)
  have he : hAt (P++mountain a) (P.length+a) = hAt (mountain a) a := by
    simp only [hAt, List.take_append,
      List.take_of_length_le (by omega : P.length ≤ P.length+a),
      Nat.add_sub_cancel_left, ht_append, hP.1, zero_add]
  rw [he, mountain_height] at hh
  simp only [min_self, Nat.sub_self, Nat.zero_min, Nat.cast_zero, sub_zero] at hh
  exact_mod_cast hh

variable {n : ℕ} [NeZero n]

/-- A final mountain in a direct child word of a base hill.
The child may be a bulge, a dent, or the top dent. -/
def ChildTailAt (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  ∃ oD ∈ blocks ((word x).rotate (cut0 x).val), ∃ o H,
    (o,H) ∈ hills oD.2 ∧ ∃ u P, (u,P++mountain a) ∈ children H ∧ IsDyck P ∧
    st = cut0 x + ((oD.1+o+u+P.length : ℕ) : Fin n)

end MMN.Glider

namespace MMN.Flip
open KneserW KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem childTailAt_slowRightmost {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hx : 2*x.card < n) (ha : 0 < a) (hc : ChildTailAt x a st) :
    SlowRightmost x a st := by
  obtain ⟨⟨d,D⟩,hD,o,H,hH,u,P,hchild,hP,rfl⟩ := hc
  have hdy := cut_blocks_dyck x hx (d,D) hD
  have hh := hills_spec hdy hH
  have hshort := children_short H hh.1 hh.2 _ hchild
  have hsmall := children_maxH_lt H hh.1 hh.2 (hills_primitive hdy hH) _ hchild
  dsimp at hshort hsmall
  have hspeed : a < maxH H := (mountain_suffix_maxH P hP a).trans_lt hsmall
  have hlen : H.length ≤ D.length := hills_length_le hH
  have hroot : (Gl.mk (ups H) (dns H)).shift o ∈ gamma D := root_mem_gammaF hH
  have hmroot : (Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length ∈
      gammaF D.length (P++mountain a) := by
    have hdpos : D.length ≠ 0 := by
      simp only [List.length_append,mountain_length] at hshort
      omega
    obtain ⟨f,hf⟩ := Nat.exists_eq_succ_of_ne_zero hdpos
    rw [hf]
    exact mountain_suffix_root_mem_gammaF P hP a f ha
  have hmchild := mem_gammaF_child hH hchild hmroot
  change (((Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length).shift u).shift o ∈
    gamma D at hmchild
  have hmem := placeGlider_mem hD hmchild
  have hmemroot := placeGlider_mem hD hroot
  have hend := child_endpoint_root H hh.1 hh.2 u (P++mountain a) hchild
  simp only [List.length_append,mountain_length] at hend
  constructor
  · refine ⟨_,hmem,?_,?_,?_⟩
    · simp [placeGlider, Gl.shift, GlV.speed]
    · simp only [placeGlider, Gl.shift, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro j hj
      push_cast
      ring
    · simp only [placeGlider, Gl.shift, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro j hj
      push_cast
      ring
  · apply no_slowBlock_at_other_glider x hx a ha _ _ hmemroot
    · change _ ∈ ((ups H).map (o+·)).map (fun j => cut0 x+((d+j : ℕ) : Fin n)) ++
        ((dns H).map (o+·)).map (fun j => cut0 x+((d+j : ℕ) : Fin n))
      rw [← List.map_append, ← List.map_append]
      apply List.mem_map.mpr
      refine ⟨o+(u+(P.length+2*a)),List.mem_map.mpr ⟨_,hend,rfl⟩,?_⟩
      push_cast
      ring
    · simpa [placeGlider, Gl.shift, GlV.speed, ups] using (ne_of_gt hspeed)

#print axioms childTailAt_slowRightmost
end MMN.Flip
