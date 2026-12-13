import MMNStationaryChild

/-! A released mountain immediately before a higher base hill is rightmost.
No openness condition is imposed on the higher hill. -/
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- Adjacent base hills, the first a mountain of speed a and the second higher. -/
def BaseBeforeHigherAt (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  ∃ oD ∈ blocks ((word x).rotate (cut0 x).val), ∃ o H,
    (o,mountain a) ∈ hills oD.2 ∧
    (o+2*a,H) ∈ hills oD.2 ∧ a < maxH H ∧
    st = cut0 x + ((oD.1+o : ℕ) : Fin n)

end MMN.Glider

namespace MMN.Flip
open KneserW KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem baseBeforeHigherAt_slowRightmost {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hx : 2*x.card < n) (ha : 0 < a) (hc : BaseBeforeHigherAt x a st) :
    SlowRightmost x a st := by
  obtain ⟨⟨d,D⟩,hD,o,H,hM,hH,hspeed,rfl⟩ := hc
  have hdy := cut_blocks_dyck x hx (d,D) hD
  have hh := hills_spec hdy hH
  have hroot : (Gl.mk (ups H) (dns H)).shift (o+2*a) ∈ gamma D :=
    root_mem_gammaF hH
  have hmroot : (Gl.mk (List.range a) ((List.range a).map (a+·))).shift o ∈ gamma D := by
    simpa [gamma, (mountain_roots a).1,(mountain_roots a).2] using
      (root_mem_gammaF (f := D.length) hM)
  have hmem := placeGlider_mem hD hmroot
  have hmemroot := placeGlider_mem hD hroot
  have hzero : 0 ∈ ups H := by
    apply List.mem_map.mpr
    refine ⟨0,List.mem_range.mpr (by omega),?_⟩
    exact lastUp_one H hh.1 hh.2 (hills_primitive hdy hH)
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
    · apply List.mem_append_left
      change _ ∈ ((ups H).map (o+2*a+·)).map (fun j => cut0 x+((d+j : ℕ) : Fin n))
      apply List.mem_map.mpr
      refine ⟨o+2*a,List.mem_map.mpr ⟨0,hzero,by simp⟩,?_⟩
      push_cast
      ring
    · simpa [placeGlider, Gl.shift, GlV.speed, ups] using (ne_of_gt hspeed)

/-- A sufficient local hill description for stationary persistence. -/
def StationaryCertificate (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  ChildTailAt (fac x) a st ∨ BaseBeforeHigherAt (fac x) a st

/-- Both structural subcases give the complete stationary conclusion. -/
theorem stationary_of_certificate {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hx : 2*x.card < n) (ha : 0 < a) (hc : StationaryCertificate x a st) :
    SlowRightmost (fac x) a st := by
  have hy : 2*(fac x).card < n := by rw [card_fac x hx]; exact hx
  exact hc.elim (childTailAt_slowRightmost hy ha) (baseBeforeHigherAt_slowRightmost hy ha)

/-- The certificate also excludes the advancing candidate, using disjointness. -/
theorem stationary_certificate_unexposed {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hx : 2*x.card < n) (ha : 0 < a) (hc : StationaryCertificate x a st) :
    ¬ OpenBlock a (st+(a : Fin n)) (fac x) := by
  intro ho
  have hy : 2*(fac x).card < n := by rw [card_fac x hx]; exact hx
  exact slow_candidates_exclusive (fac x) hy a ha st
    ⟨(stationary_of_certificate hx ha hc).1,ho.slowBlock hy ha⟩

#print axioms baseBeforeHigherAt_slowRightmost
#print axioms stationary_of_certificate
#print axioms stationary_certificate_unexposed
end MMN.Flip
