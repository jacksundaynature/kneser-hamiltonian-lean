import MMNFinal
import O23Orbit
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step Finset Fin.CommRing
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
def N8In : Prop := HBase ∧ HMove ∧ HStay ∧ HPred
variable {n : ℕ} [NeZero n]
def cnt1 (w : Finset (Fin n)) : ℕ :=
  (Q 0 (MMN.word w) - Q 1 (MMN.word w)) - (Q 1 (MMN.word w) - Q 2 (MMN.word w))
def S1 (w w' : Finset (Fin n)) (s : Fin n) : Prop :=
  s ∈ w ∧ s + 1 ∉ w ∧ s + 2 ∉ w ∧ s + 2 ∉ fac w ∧ w' = sw s w
def S2 (w w' : Finset (Fin n)) (s : Fin n) : Prop :=
  s ∉ w ∧ s + 1 ∈ w ∧ s + 2 ∉ w ∧ 0 < hY w (s + 1) ∧ w' = sw (s + 1) w
def S3 (w w' : Finset (Fin n)) (s : Fin n) : Prop :=
  s ∈ w ∧ s + 1 ∉ w ∧ s + 2 ∈ w ∧ w' = sw (s + 1) w
def PState (w w' : Finset (Fin n)) (s : Fin n) : Prop := S1 w w' s ∨ S2 w w' s ∨ S3 w w' s
def Rm (w : Finset (Fin n)) (s : Fin n) : Prop := SlowBlock w 1 s ∧ ¬ SlowBlock w 1 (s + 2)
def Train (w : Finset (Fin n)) (L : Fin n) : Prop :=
  SlowBlock w 1 L ∧ SlowBlock w 1 (L + 2) ∧
    ((L ∈ w ∧ L + 1 ∈ fac w ∧ L + 2 ∈ w ∧ L + 3 ∈ fac w) ∨
      (L ∈ fac w ∧ L + 1 ∈ w ∧ L + 2 ∈ fac w ∧ L + 3 ∈ w))
end MMN.O23
