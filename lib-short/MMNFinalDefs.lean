import MMNDisj
import MMNTop
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing
variable {n : ℕ} [NeZero n]
def nuF (x : Finset (Fin n)) : ℕ := Q 0 (MMN.word x) - Q 1 (MMN.word x)
def v1F (x : Finset (Fin n)) : ℕ :=
  ((List.range n).filter fun s => decide (Q s (MMN.word x) - Q (s + 1) (MMN.word x) = nuF x)).length
def FlipVertex : Prop :=
  ∀ (n : ℕ) [NeZero n] (k : ℕ), 1 ≤ k → 2 * k + 3 ≤ n → ∀ x : Finset (Fin n), x.card = k →
    ∀ p : Fin n, 2 ≤ nuF x → ∃ t, chiPat p (v1F x) (fac^[t] x)
def Good0 (p : Fin n) (P0 : List ℕ) (z : Finset (Fin n)) : Prop :=
  ∃ i, (i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) ∧ ∃ w, MMN.Rules.Rel i false p z w ∧ PLT P0 (psiX w)
def Good (p : Fin n) (P0 : List ℕ) (z : Finset (Fin n)) : Prop :=
  Good0 p P0 z ∨ ∃ w, MMN.Rules.Rel 9 false p z w ∧ ∃ t, Good0 p P0 (fac^[t] w)
def O2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (i : ℕ) (x y y' : Finset (Fin n)), 2 * x.card + 3 ≤ n → (i = 2 ∨ i = 4) →
    MMN.Rules.Rel i false 0 x y → MMN.Rules.Rel i true 0 x y' →
      (∃ t, Good 0 (psiX x) (fac^[t] y)) ∨ ∃ t, Good 0 (psiX x) (fac^[t] y')
def O3 : Prop :=
  ∀ (n : ℕ) [NeZero n] (x y : Finset (Fin n)), 2 * x.card + 3 ≤ n → MMN.Rules.Rel 9 false 0 x y →
    ∃ t, Good0 0 (psiX x) (fac^[t] y)
noncomputable def ruleOf (p : Fin n) (x : Finset (Fin n)) : ℕ := by
  classical
  exact if h : ∃ i, Pat i p x then Nat.find h else 0
noncomputable def img (i : ℕ) (v : Bool) (p : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact if h : ∃ y, MMN.Rules.Rel i v p x y then Classical.choose h else x
noncomputable def alpha (p : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact if (ruleOf p x = 2 ∨ ruleOf p x = 4) ∧
      ¬ ∃ t, Good p (psiX x) (fac^[t] (img (ruleOf p x) false p x)) then
    img (ruleOf p x) true p x else img (ruleOf p x) false p x
noncomputable def U (k : ℕ) (p : Fin n) : List (MMN.V n k × MMN.V n k) := by
  classical
  exact ((Finset.univ : Finset (MMN.V n k × MMN.V n k)).filter
    fun q => (∃ i, Pat i p q.1.1) ∧ q.2.1 = alpha p q.1.1).toList
end MMN.Final
