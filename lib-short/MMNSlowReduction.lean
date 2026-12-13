import MMNSlowStatic
import MMNLocalTracking
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
def SlowStep (x : Finset (Fin n)) : Prop :=
  ∀ st, SlowRightmost x (v1 x) st →
    SlowRightmost (fac x) (v1 x) st ∨
      (SlowRightmost (fac x) (v1 x) (st + (v1 x : Fin n)) ∧
        OpenBlock (v1 x) (st + (v1 x : Fin n)) (fac x))
theorem flip_vertex_of_slowSteps (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) (hstep : ∀ t, SlowStep (fac^[t] x)) (p : Fin n) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) := flip_vertex_of_advancingTrack x (by
    obtain ⟨st, hst⟩ := exists_slowRightmost x hx hpos
    refine advancingTrack_of_local_rule x hx _ (SlowRightmost · (v1 x) ·) st hst
      (fun t q hq => by simpa using hq.1.matched (by rwa [card_iterate_fac x hx]) 0 (by have := v1_pos x; omega)) fun t q hq => ?_
    grind [SlowStep, v1_iterate_fac x hx, Function.iterate_succ_apply']) p
end MMN.Flip
