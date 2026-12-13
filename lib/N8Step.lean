import N8Moving
import N8Base
import N8Final
import N8Copy13

/-! N8 hand-over skeleton: the minimum-speed one-step correspondence (`MinimumForward`).
Definitions `SlowBlock`, `OpenBlock`, `MinimumForward` are verbatim copies of the ones used in the
N8 work (namespace changed), so that the final theorem can be transported 1:1.
Numerical evidence for every statement: `check_carry.py` (all vertices, n ≤ 15).
See `PLAN_STEP.md` for the proof sketches. -/

namespace MMN.N8Step

open KneserFactor KneserW MMN.Glider Fin.CommRing

variable {n : ℕ} [NeZero n]

/-! ## S1. Height (carry): `hY`, `hY_succ`, `mem_fac_iff_hY_pos` — proved in `N8Height.lean`. -/

/-! ## S2. Static facts about minimum gliders -/

-- `baseMountain_slowBlock`: proved with this exact statement (same name) in the imported N8 files.

-- `peak_run`: proved with this exact statement (same name) in the imported N8 files.

-- `valley_run`: proved with this exact statement (same name) in the imported N8 files.

/-- S2d (sibling). A mountain right after a normal minimum glider is a minimum glider. -/
theorem sibling_mountain (x : Finset (Fin n)) (hx : 2 * x.card < n) (st : Fin n)
    (hs : SlowBlock x (v1 x) st) (hn : st ∈ x)
    (h1 : ∀ j < v1 x, st + ((2 * v1 x + j : ℕ) : Fin n) ∈ x)
    (hz : ∀ j < v1 x, st + ((3 * v1 x + j : ℕ) : Fin n) ∈ fac x) :
    SlowBlock x (v1 x) (st + ((2 * v1 x : ℕ) : Fin n)) := by
  exact sibling_slow hx hs hn h1 hz

/-! ## S3. The moving case (elementary) -/

/-- S3. A normal minimum glider whose peak boundary has carry 0 moves by its speed; the image
is open unless a minimum glider of `x` follows immediately. -/
theorem minimum_moving (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st) (hn : st ∈ x)
    (h0 : hY (fac x) (st + (v1 x : Fin n)) = 0) :
    SlowBlock (fac x) (v1 x) (st + (v1 x : Fin n)) ∧
      (¬ SlowBlock x (v1 x) (st + ((2 * v1 x : ℕ) : Fin n)) →
        OpenBlock (v1 x) (st + (v1 x : Fin n)) (fac x)) := by
  exact minimum_moving' x hx hpos st hs hn h0

/-! ## S4. The stationary cases -/

/-- S4a. An inverted minimum glider at carry 0 becomes a base mountain of `fac x`. -/
theorem minimum_stationary_base (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st) (hi : st ∉ x)
    (h0 : hY (fac x) st = 0) : SlowBlock (fac x) (v1 x) st := by
  exact stationary_base x hx (v1 x) st hs hi h0

/-- S4b. The remaining stationary cases (normal with carry `≥ v1 x` at `st`, or inverted with
positive carry): the block is copied into a dent / bulge / top dent of the hill of `fac x` that
is created by the moving glider whose interval `I` contains `st` (paper Lemma 24, carry form).
This is the heavy part; its sub-lemmas R1–R4 are in `PLAN_STEP.md`. -/
theorem minimum_stationary_copy (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st)
    (hm : ¬ (st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0))
    (hb : ¬ (st ∉ x ∧ hY (fac x) st = 0)) : SlowBlock (fac x) (v1 x) st := by
  exact MMN.N8Copy.minimum_stationary_copy x hx hpos st hs hm hb

/-! ## S5. Assembly -/

theorem minimum_forward (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card) :
    MinimumForward x := by
  intro st hs
  by_cases hm : st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0
  · exact Or.inr (minimum_moving x hx hpos st hs hm.1 hm.2)
  · left
    by_cases hb : st ∉ x ∧ hY (fac x) st = 0
    · exact minimum_stationary_base x hx hpos st hs hb.1 hb.2
    · exact minimum_stationary_copy x hx hpos st hs hm hb

/-- S4b for every vertex, in the form used by the bridge to `FlipVertex`. -/
theorem stationaryCopy_all (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card) :
    StationaryCopy x :=
  fun st hs hm hb => minimum_stationary_copy x hx hpos st hs hm hb

end MMN.N8Step

#print axioms MMN.N8Step.minimum_forward
#print axioms MMN.N8Step.stationaryCopy_all
