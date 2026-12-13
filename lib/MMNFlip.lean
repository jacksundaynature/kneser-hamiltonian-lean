import MMNSlowReduction
import MMNUnitTracking
import MMNUniformOrbit
import MMNStationaryBase

import MMNMinimumCorrespondence
import N8Step

/-! T8 `flip_vertex` with its exact original statement. The former gap, global forward existence
for minimum gliders, is supplied by the N8 step (`MMN.N8Step.minimum_forward`, `N8Step.lean`). -/
namespace MMN.Flip
open KneserFactor KneserW Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- Missing dynamic kernel, without a bijectivity or image-rightmostness assumption. -/
theorem minimum_forward_images_OPEN (x : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (h2 : 2 ≤ nu x) (hq : 0 < Q 1 (word x))
    (_hu : ¬ UniformRuns (v1 x) x) : MinimumForward x := by
  have hpos : 0 < x.card := by have := nu_le_card x; omega
  exact MMN.N8Step.minimum_forward x (by omega) hpos

/-- Compatibility with the previous residual interface; no placeholder here. -/
theorem nonuniform_unexposed_residual_OPEN (x : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (h2 : 2 ≤ nu x) (hq : 0 < Q 1 (word x))
    (hu : ¬ UniformRuns (v1 x) x) (st : Fin n)
    (hst : SlowRightmost x (v1 x) st)
    (hm : ¬ OpenBlock (v1 x) (st+(v1 x : Fin n)) (fac x))
    (_hc : ¬ StationaryCertificate x (v1 x) st) :
    SlowRightmost (fac x) (v1 x) st := by
  have hpos : 0 < x.card := by have := nu_le_card x; omega
  have hs := slowStep_of_minimumForward x (by omega) hpos
    (minimum_forward_images_OPEN x hn h2 hq hu)
  exact (slowStep_iff_unexposed_stays x (by omega)).mp hs st hst hm

/-- The original obligation, dispatched through the proved structural subcases. -/
theorem nonuniform_unexposed_stays_OPEN (x : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (h2 : 2 ≤ nu x) (hq : 0 < Q 1 (word x))
    (hu : ¬ UniformRuns (v1 x) x) (st : Fin n)
    (hst : SlowRightmost x (v1 x) st)
    (hm : ¬ OpenBlock (v1 x) (st+(v1 x : Fin n)) (fac x)) :
    SlowRightmost (fac x) (v1 x) st := by
  by_cases hc : StationaryCertificate x (v1 x) st
  · exact stationary_of_certificate (by omega) (v1_pos x) hc
  · exact nonuniform_unexposed_residual_OPEN x hn h2 hq hu st hst hm hc

/-- Compatibility statement, now reduced to closed stationary transitions. -/
theorem nonuniform_slowRightmost_step_OPEN (x : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (h2 : 2 ≤ nu x) (hq : 0 < Q 1 (word x))
    (hu : ¬ UniformRuns (v1 x) x) : SlowStep x := by
  apply (slowStep_iff_unexposed_stays x (by omega)).mpr
  exact fun st hst hm => nonuniform_unexposed_stays_OPEN x hn h2 hq hu st hst hm

/-- T8 with its exact original statement. The uniform and all-unit sectors
are proved; only the indicated nonuniform local transition remains open. -/
theorem flip_vertex {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n) (x : Finset (Fin n))
    (hx : x.card = k) (p : Fin n) (h2 : 2 ≤ nu x) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) := by
  have hxroom : 2*x.card < n := by omega
  by_cases hu : UniformRuns (v1 x) x
  · exact flip_vertex_of_uniformRuns x (by omega) hxroom hu p
  by_cases hq : Q 1 (word x) = 0
  · exact flip_vertex_of_Q_one_zero x (by omega) hxroom hq p
  have hqpos : 0 < Q 1 (word x) := Nat.pos_of_ne_zero hq
  apply flip_vertex_of_slowSteps x hxroom (by omega) ?_ p
  intro t
  apply nonuniform_slowRightmost_step_OPEN (fac^[t] x)
    (by rw [card_iterate_fac x hxroom, hx]; exact hn)
    (by simpa only [nu_iterate_fac x hxroom] using h2)
    (by simpa only [Q_iterate_fac x hxroom] using hqpos)
  rw [v1_iterate_fac x hxroom, uniformRuns_iterate_iff x hxroom]
  exact hu

#print axioms minimum_forward_images_OPEN
#print axioms nonuniform_unexposed_residual_OPEN
#print axioms nonuniform_unexposed_stays_OPEN
#print axioms nonuniform_slowRightmost_step_OPEN
#print axioms flip_vertex
end MMN.Flip
