import MMNDisjPending
import MMNDisjRange

/-! Fixed N10 targets, with all remaining gaps isolated in MMNDisjPending. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- **T10.1 (`X_i ∩ X_j = ∅`).** A vertex matches at most one rule. -/
theorem dom_disjoint (i j : ℕ) (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hi : Pat i p x) (hj : Pat j p x) : i = j := by
  rcases dom_disjoint_reduction i j p x hi hj with h | ⟨hi4, hj4⟩
  · exact h
  · exact pending_dom_odd i j p x hn hi4 hj4 hi hj

/-- **T10.2 (`Y_i ∩ X_j = ∅`).** No image (either variant) matches a rule. -/
theorem img_not_dom (i j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : MMN.Rules.Rel i v p x y) : ¬ Pat j p y := by
  exact pending_img_not_dom i j v p x y hn h

/-- **T10.3 (`Y_i ∩ Y_j = ∅`, any variants).** With `rule_inj` (N9) the map `x ↦ α(x)` is
injective on `X`. -/
theorem img_disjoint (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n) (h : MMN.Rules.Rel i v p x y)
    (h' : MMN.Rules.Rel j v' p x' y) : i = j := by
  exact pending_img_disjoint i j v v' p x x' y hn hn' h h'

/-- **T10.4 (eqs. (siU)/(siS)).** A vertex `s_m = {m, …, m+k-1}` occurs in a connector only for
`m ∈ p + 2 + [0, ℓ)`. (The image cases include both α₁ and α₅.) -/
theorem sBlock_range (k m : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n) (p : Fin n)
    (h : (∃ i, Pat i p (MMN.sBlock n k m)) ∨
      ∃ i v x, x.card = k ∧ MMN.Rules.Rel i v p x (MMN.sBlock n k m)) :
    ∃ j < n - 2 * k, ((p.val + 2 + j : ℕ) : Fin n) = (m : Fin n) := by
  exact sBlock_range_proved k m hk hn p h

/-- **T10.5 (coverage, the decision tree).** Every vertex with at least two gliders that shows the
χ-pattern of its minimum speed at `p` lies in one of `X_2, …, X_9`. -/
theorem coverage (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (h2 : 2 ≤ nuV x)
    (hchi : chiPat p (vv x 1) x) : ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i p x := by
  exact pending_coverage p x hn h2 hchi

end MMN.Disj

#print axioms MMN.Disj.dom_disjoint

#print axioms MMN.Disj.img_not_dom

#print axioms MMN.Disj.img_disjoint

#print axioms MMN.Disj.sBlock_range

#print axioms MMN.Disj.coverage
