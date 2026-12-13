import MMNSlowStatic
import MMNLocalTracking

/-! The full fixed target reduces to a single local glider transition.
The static existence and unbounded-motion parts are proved separately. -/
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- One time step for the rightmost glider of a minimum-speed train. -/
def SlowStep (x : Finset (Fin n)) : Prop :=
  ∀ st, SlowRightmost x (v1 x) st →
    SlowRightmost (fac x) (v1 x) st ∨
      (SlowRightmost (fac x) (v1 x) (st + (v1 x : Fin n)) ∧
        OpenBlock (v1 x) (st + (v1 x : Fin n)) (fac x))

/-- All positions of every glider are complemented in one factor step.
This is a consequence of the N7 partition, not yet a tracking bijection. -/
theorem SlowBlock.complemented {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hx : 2 * x.card < n) (j : ℕ) (hj : j < 2 * a) :
    st + (j : Fin n) ∈ fac x ↔ st + (j : Fin n) ∉ x := by
  constructor
  · intro hf hm
    exact Finset.disjoint_left.mp (disjoint_fac x hx) hm hf
  · intro hn
    exact (hs.matched hx j hj).resolve_left hn

/-- Local slow-glider tracking alone implies an advancing track. In particular,
no integrated motion equation or period of labelled gliders is required. -/
theorem advancingTrack_of_slowSteps (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) (hstep : ∀ t, SlowStep (fac^[t] x)) :
    AdvancingTrack x (v1 x) := by
  obtain ⟨st,hst⟩ := exists_slowRightmost x hx hpos
  apply advancingTrack_of_local_rule x hx (v1 x)
    (fun z q => SlowRightmost z (v1 x) q) st hst
  · intro t q hq
    have hc : 2 * (fac^[t] x).card < n := by rw [card_iterate_fac x hx]; exact hx
    have hm := hq.1.matched hc 0 (by have := v1_pos x; omega)
    simpa only [Nat.cast_zero, add_zero] using hm
  · intro t q hq
    have hs := hstep t
    simp only [SlowStep, v1_iterate_fac x hx] at hs
    simpa only [Function.iterate_succ_apply'] using hs q hq

/-- Conditional T8, with only the local transition hypothesis remaining. -/
theorem flip_vertex_of_slowSteps (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) (hstep : ∀ t, SlowStep (fac^[t] x)) (p : Fin n) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) :=
  flip_vertex_of_advancingTrack x (advancingTrack_of_slowSteps x hx hpos hstep) p

#print axioms SlowBlock.complemented
#print axioms advancingTrack_of_slowSteps
#print axioms flip_vertex_of_slowSteps
end MMN.Flip
