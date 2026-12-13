import MMNDisjImagePairs
import MMNDisjLowPairsC

/-! The two remaining image-separation obligations. Domain separation and coverage are proved. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- Completed odd-rule separation, retained under its original compatibility name. -/
theorem pending_dom_odd (i j : ℕ) (p : Fin n) (x : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi4 : 4 ≤ i) (hj4 : 4 ≤ j)
    (hi : Pat i p x) (hj : Pat j p x) : i = j := by
  exact dom_odd_proved i j p x hn hi4 hj4 hi hj

/-- Images of rules 1--5 avoid every domain (`low_not_dom`). -/
theorem pending_img_not_dom_low (i j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi : i ≤ 5)
    (h : MMN.Rules.Rel i v p x y) : ¬ Pat j p y :=
  low_not_dom i j v p x y hn hi h

/-- T10.2 reduced to the 45 domain/image pairs with image index at most five. -/
theorem pending_img_not_dom (i j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : MMN.Rules.Rel i v p x y) : ¬ Pat j p y := by
  by_cases hi : i ≤ 5
  · exact pending_img_not_dom_low i j v p x y hn hi h
  have hi9 := (pat_index i p x (rel_pat i v p x y h)).2
  interval_cases i
  · exact image6_not_dom j v p x y h
  · exact image7_not_dom j v p x y h
  · exact image8_not_dom j v p x y h
  · exact image9_not_dom j v p x y h

/-- The distinct image pairs whose smaller index is at most five (`low_disjoint`). -/
theorem pending_img_disjoint_low (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (hi : i ≤ 5) (hij : i < j) (h : MMN.Rules.Rel i v p x y)
    (h' : MMN.Rules.Rel j v' p x' y) : False :=
  low_disjoint i j v v' p x x' y hn hn' hi hij h h'

/-- T10.3 reduced to pairs involving one of rules 1--5. -/
theorem pending_img_disjoint (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n) (h : MMN.Rules.Rel i v p x y)
    (h' : MMN.Rules.Rel j v' p x' y) : i = j := by
  wlog hij : i < j
  · by_cases he : i = j
    · exact he
    · exact (this j i v' v p x' x y hn' hn h' h (by omega)).symm
  by_cases hi : i ≤ 5
  · exact (pending_img_disjoint_low i j v v' p x x' y hn hn' hi hij h h').elim
  · exact image_high_disjoint i j v v' p x x' y hn hn' (by omega) (by omega) h h'

/-- Completed T10.5, retained under its original compatibility name. -/
theorem pending_coverage (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (h2 : 2 ≤ nuV x)
    (hchi : chiPat p (vv x 1) x) : ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i p x := by
  exact coverage_proved p x hn h2 hchi

end MMN.Disj
