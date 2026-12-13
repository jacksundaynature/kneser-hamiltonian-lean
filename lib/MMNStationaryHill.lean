import MMNOpenRecognition

/-! Recognition of a captured mountain in the top dent of a base hill.
The hypotheses below are word/height data, not glider membership assumptions. -/
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing

theorem root_mem_gammaF {D H : List Bool} {o f : ℕ}
    (hh : (o,H) ∈ hills D) :
    (Gl.mk (ups H) (dns H)).shift o ∈ gammaF (f+1) D := by
  rw [gammaF_succ]
  exact List.mem_flatMap.mpr ⟨(o,H),hh,List.mem_map.mpr
    ⟨⟨ups H,dns H⟩,List.mem_cons_self,rfl⟩⟩

theorem mountain_root_mem_gammaF (a f : ℕ) (ha : 0 < a) :
    Gl.mk (List.range a) ((List.range a).map (a+·)) ∈
      gammaF (f+1) (mountain a) := by
  have hh := suffix_hill [] (mountain a) (by simp [IsDyck]) (mountain_dyck a)
    (by intro he; have := congrArg List.length he; simp at this; omega)
    (by intro t ht hlt; exact mountain_primitive a t ht (by simpa using hlt))
  have hr := root_mem_gammaF (f := f) hh
  simpa [Gl.shift, Function.comp_def, (mountain_roots a).1, (mountain_roots a).2] using hr

variable {n : ℕ} [NeZero n]

def placeGlider (c : Fin n) (o : ℕ) (g : Gl) : GlV n :=
  ⟨g.A.map (fun j => c+((o+j : ℕ) : Fin n)),
   g.B.map (fun j => c+((o+j : ℕ) : Fin n))⟩

theorem placeGlider_mem {x : Finset (Fin n)} {oD : ℕ × List Bool} {g : Gl}
    (hD : oD ∈ blocks ((word x).rotate (cut0 x).val)) (hg : g ∈ gamma oD.2) :
    placeGlider (cut0 x) oD.1 g ∈ gliders x :=
  List.mem_flatMap.mpr ⟨oD,hD,List.mem_map.mpr ⟨g,hg,rfl⟩⟩

/-- The complemented top dent is exactly one nonempty mountain. -/
def TopDentAt (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  ∃ oD ∈ blocks ((word x).rotate (cut0 x).val), ∃ o H,
    (o,H) ∈ hills oD.2 ∧
    (seg H (peak H) ((dns H).headD 0)).map not = mountain a ∧
    st = cut0 x + ((oD.1+o+peak H : ℕ) : Fin n)

end MMN.Glider

namespace MMN.Flip
open KneserW KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- A position in a glider of a different speed cannot start a block of speed a. -/
theorem no_slowBlock_at_other_glider (x : Finset (Fin n)) (hx : 2*x.card < n)
    (a : ℕ) (ha : 0 < a) (st : Fin n) (g : GlV n) (hg : g ∈ gliders x)
    (hp : st ∈ g.A ++ g.B) (hs : g.speed ≠ a) : ¬ SlowBlock x a st := by
  rintro ⟨q,hq,hqa,hA,hB⟩
  have hpq : st ∈ q.A := by
    rw [hA]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr ha,by simp⟩
  have he := glider_eq_of_shared_position x hx g q hg hq st hp
    (List.mem_append_left _ hpq)
  exact hs (he ▸ hqa)

/-- In a top dent, the endpoint is a step of the faster enclosing root.
This proves both persistence of the pair and absence of a following equal-speed glider. -/
theorem topDentAt_slowRightmost {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hx : 2*x.card < n) (ha : 0 < a) (hc : TopDentAt x a st) :
    SlowRightmost x a st := by
  obtain ⟨⟨d,D⟩,hD,o,H,hH,hm,rfl⟩ := hc
  have hdy := cut_blocks_dyck x hx (d,D) hD
  have hh := hills_spec hdy hH
  have hchild : (peak H,(seg H (peak H) ((dns H).headD 0)).map not) ∈ children H := by
    simp [children]
  have hshort := children_short H hh.1 hh.2 _ hchild
  have hsmall := children_maxH_lt H hh.1 hh.2 (hills_primitive hdy hH) _ hchild
  dsimp at hshort hsmall
  rw [hm, mountain_length] at hshort
  rw [hm, mountain_maxH] at hsmall
  have hlen : H.length ≤ D.length := hills_length_le hH
  have hroot : (Gl.mk (ups H) (dns H)).shift o ∈ gamma D :=
    root_mem_gammaF hH
  have hmroot : Gl.mk (List.range a) ((List.range a).map (a+·)) ∈
      gammaF D.length (mountain a) := by
    obtain ⟨f,hf⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D.length ≠ 0)
    rw [hf]
    exact mountain_root_mem_gammaF a f ha
  have hmchild := mem_gammaF_child hH hchild (hm ▸ hmroot)
  change ((Gl.mk (List.range a) ((List.range a).map (a+·))).shift (peak H)).shift o ∈
    gamma D at hmchild
  have hmem := placeGlider_mem hD hmchild
  have hmemroot := placeGlider_mem hD hroot
  have hhead : (dns H).headD 0 = lastDown H (maxH H) := by
    simpa [dns, List.map_reverse] using down_head H (maxH_pos hh.1 hh.2)
  have hend : (dns H).headD 0 = peak H+2*a := by
    have hs := congrArg List.length hm
    have hbound : (dns H).headD 0 < H.length := by
      rw [hhead]
      exact (lastDown_spec H hh.1.1 (maxH_pos hh.1 hh.2) le_rfl).2.1
    simp only [List.length_map, length_seg H _ (Nat.le_of_lt hbound), mountain_length] at hs
    omega
  have hB : peak H+2*a ∈ dns H := by
    rw [← hend, hhead]
    apply List.mem_map.mpr
    refine ⟨maxH H-1,List.mem_reverse.mpr (List.mem_range.mpr (by omega)),?_⟩
    congr 1
    omega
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
    · apply List.mem_append_right
      change _ ∈ ((dns H).map (o+·)).map (fun j => cut0 x+((d+j : ℕ) : Fin n))
      apply List.mem_map.mpr
      refine ⟨o+(peak H+2*a),List.mem_map.mpr ⟨peak H+2*a,hB,rfl⟩,?_⟩
      push_cast
      ring
    · simpa [placeGlider, Gl.shift, GlV.speed, ups] using (ne_of_gt hsmall)

#print axioms no_slowBlock_at_other_glider
#print axioms topDentAt_slowRightmost
end MMN.Flip
