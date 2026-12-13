import MMNFinal
import O23Orbit

/-! # O2/O3: the N8 input as named hypotheses, and the push / train states

The four hypotheses are statements about the minimum-speed slow blocks of N8 (definitions of
`MMN.N8Step`, i.e. `h1/n8/N8Height.lean`). They are stated here exactly as the N8 work proves them,
so that they can be replaced by the theorems once N8 is finished:
* `HBase`  = `N8Step.baseMountain_slowBlock` (S2a);
* `HMove`  = `N8Step.minimum_moving` (S3);
* `HStay`  = `N8Step.minimum_stationary_base` + `N8Step.minimum_stationary_copy` (S4a, S4b);
* `HPred`  = Codex `MMN.Flip.minimumForward_predecessor` (follows from `MinimumForward`).
Plan and numbering: `h1/PLAN_O23.md`; model: `h1/o23/o23_check.py`. -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step Finset Fin.CommRing

/-! ## The N8 input -/

def HBase : Prop :=
  ∀ (n : ℕ) [NeZero n] (y : Finset (Fin n)), 2 * y.card < n → ∀ (a : ℕ), 0 < a → ∀ t : Fin n,
    hY y t = 0 → (∀ j < a, t + (j : Fin n) ∈ y) → (∀ j < a, t + ((a + j : ℕ) : Fin n) ∉ y) →
      SlowBlock y a t

def HMove : Prop :=
  ∀ (n : ℕ) [NeZero n] (x : Finset (Fin n)), 2 * x.card < n → 0 < x.card → ∀ st : Fin n,
    SlowBlock x (v1 x) st → st ∈ x → hY (fac x) (st + (v1 x : Fin n)) = 0 →
      SlowBlock (fac x) (v1 x) (st + (v1 x : Fin n)) ∧
        (¬ SlowBlock x (v1 x) (st + ((2 * v1 x : ℕ) : Fin n)) →
          OpenBlock (v1 x) (st + (v1 x : Fin n)) (fac x))

def HStay : Prop :=
  ∀ (n : ℕ) [NeZero n] (x : Finset (Fin n)), 2 * x.card < n → 0 < x.card → ∀ st : Fin n,
    SlowBlock x (v1 x) st → ¬ (st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0) →
      SlowBlock (fac x) (v1 x) st

def HPred : Prop :=
  ∀ (n : ℕ) [NeZero n] (x : Finset (Fin n)), 2 * x.card < n → 0 < x.card → ∀ t : Fin n,
    SlowBlock (fac x) (v1 x) t → ∃ s, SlowBlock x (v1 x) s ∧ (t = s ∨ t = s + (v1 x : Fin n))

/-- The whole N8 input. -/
def N8In : Prop := HBase ∧ HMove ∧ HStay ∧ HPred

variable {n : ℕ} [NeZero n]

/-- The number of speed-1 gliders, from the soliton counts (`gap 0 - gap 1`). -/
def cnt1 (w : Finset (Fin n)) : ℕ :=
  (Q 0 (MMN.word w) - Q 1 (MMN.word w)) - (Q 1 (MMN.word w) - Q 2 (MMN.word w))

/-! ## States of a pushed pair `(w, w')` relative to the tracked speed-1 block at `s` -/

/-- S1: `1 0 -` at `s` (open), `w' = sw s w`. -/
def S1 (w w' : Finset (Fin n)) (s : Fin n) : Prop :=
  s ∈ w ∧ s + 1 ∉ w ∧ s + 2 ∉ w ∧ s + 2 ∉ fac w ∧ w' = sw s w

/-- S2: inverted block `0 1` at `s`, then `0`, height positive before `s + 1`;
`w' = sw (s+1) w`. -/
def S2 (w w' : Finset (Fin n)) (s : Fin n) : Prop :=
  s ∉ w ∧ s + 1 ∈ w ∧ s + 2 ∉ w ∧ 0 < hY w (s + 1) ∧ w' = sw (s + 1) w

/-- S3: normal block `1 0` at `s` followed by `1`; `w' = sw (s+1) w`. -/
def S3 (w w' : Finset (Fin n)) (s : Fin n) : Prop :=
  s ∈ w ∧ s + 1 ∉ w ∧ s + 2 ∈ w ∧ w' = sw (s + 1) w

def PState (w w' : Finset (Fin n)) (s : Fin n) : Prop := S1 w w' s ∨ S2 w w' s ∨ S3 w w' s

/-- The tracked block: a speed-1 slow block with no speed-1 block right after it. -/
def Rm (w : Finset (Fin n)) (s : Fin n) : Prop := SlowBlock w 1 s ∧ ¬ SlowBlock w 1 (s + 2)

/-- Two adjacent speed-1 blocks of the same orientation (a train of size 2). -/
def Train (w : Finset (Fin n)) (L : Fin n) : Prop :=
  SlowBlock w 1 L ∧ SlowBlock w 1 (L + 2) ∧
    ((L ∈ w ∧ L + 1 ∈ fac w ∧ L + 2 ∈ w ∧ L + 3 ∈ fac w) ∨
      (L ∈ fac w ∧ L + 1 ∈ w ∧ L + 2 ∈ fac w ∧ L + 3 ∈ w))

end MMN.O23
