import MMNDisj
import MMNTop

/-! Unchanged definitions and explicit dynamic hypotheses from OrderN12. -/
namespace MMN.Final

open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing

variable {n : ℕ} [NeZero n]

/-! ## The dynamic hypotheses -/

/-- `ν(x)`, literally `MMN.Flip.nu x` (order N8); equals `nuV x` by `rfl`. -/
def nuF (x : Finset (Fin n)) : ℕ := Q 0 (MMN.word x) - Q 1 (MMN.word x)

/-- `v₁(x)`, literally `MMN.Flip.v1 x`; equals `vv x 1` for `x ≠ ∅` (`vv_one_of_nonempty`). -/
def v1F (x : Finset (Fin n)) : ℕ :=
  ((List.range n).filter fun s => decide (Q s (MMN.word x) - Q (s + 1) (MMN.word x) = nuF x)).length

/-- The statement of `MMN.Flip.flip_vertex` (order N8), for all `n`. -/
def FlipVertex : Prop :=
  ∀ (n : ℕ) [NeZero n] (k : ℕ), 1 ≤ k → 2 * k + 3 ≤ n → ∀ x : Finset (Fin n), x.card = k →
    ∀ p : Fin n, 2 ≤ nuF x → ∃ t, chiPat p (v1F x) (fac^[t] x)

/-- `z` leads directly to a larger partition than `P0` (rules with a single image). -/
def Good0 (p : Fin n) (P0 : List ℕ) (z : Finset (Fin n)) : Prop :=
  ∃ i, (i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) ∧ ∃ w, MMN.Rules.Rel i false p z w ∧ PLT P0 (psiX w)

/-- `Good0`, or a vertex of `X_9` whose image's cycle contains a `Good0` vertex. -/
def Good (p : Fin n) (P0 : List ℕ) (z : Finset (Fin n)) : Prop :=
  Good0 p P0 z ∨ ∃ w, MMN.Rules.Rel 9 false p z w ∧ ∃ t, Good0 p P0 (fac^[t] w)

/-- **O2** (ORDER_N8 §1): for `x ∈ X_2 ∪ X_4`, the cycle of one of the two candidate images meets
`Good(x)`. -/
def O2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (i : ℕ) (x y y' : Finset (Fin n)), 2 * x.card + 3 ≤ n → (i = 2 ∨ i = 4) →
    MMN.Rules.Rel i false 0 x y → MMN.Rules.Rel i true 0 x y' →
      (∃ t, Good 0 (psiX x) (fac^[t] y)) ∨ ∃ t, Good 0 (psiX x) (fac^[t] y')

/-- **O3** (ORDER_N8 §1): for `x ∈ X_9`, the cycle of `α₉(x)` meets `Good⁰(x)`. -/
def O3 : Prop :=
  ∀ (n : ℕ) [NeZero n] (x y : Finset (Fin n)), 2 * x.card + 3 ≤ n → MMN.Rules.Rel 9 false 0 x y →
    ∃ t, Good0 0 (psiX x) (fac^[t] y)

/-! ## The connectors -/

/-- The rule of `x` (`0` if none). -/
noncomputable def ruleOf (p : Fin n) (x : Finset (Fin n)) : ℕ := by
  classical
  exact if h : ∃ i, Pat i p x then Nat.find h else 0

/-- An image of `x` under rule `i`, variant `v` (`x` itself if there is none). -/
noncomputable def img (i : ℕ) (v : Bool) (p : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact if h : ∃ y, MMN.Rules.Rel i v p x y then Classical.choose h else x

/-- `α(x)`; for `X_2`, `X_4` the first variant if its cycle meets `Good(x)`, else the second. -/
noncomputable def alpha (p : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact if (ruleOf p x = 2 ∨ ruleOf p x = 4) ∧
      ¬ ∃ t, Good p (psiX x) (fac^[t] (img (ruleOf p x) false p x)) then
    img (ruleOf p x) true p x else img (ruleOf p x) false p x

/-- The connector list `U`: all pairs `(x, α(x))`, `x ∈ X`. -/
noncomputable def U (k : ℕ) (p : Fin n) : List (MMN.V n k × MMN.V n k) := by
  classical
  exact ((Finset.univ : Finset (MMN.V n k × MMN.V n k)).filter
    fun q => (∃ i, Pat i p q.1.1) ∧ q.2.1 = alpha p q.1.1).toList


end MMN.Final
