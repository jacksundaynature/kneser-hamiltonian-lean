import MMNRulesInj234
import MMNRulesInj56
import MMNRulesInj7
import MMNRulesInj8
import MMNRulesInj9

/-! All nine rules are injective, including comparisons across the two image variants. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- **T9.3 (injective, across the two variants).** -/
theorem rule_inj (i : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n) (h : Rel i v p x y) (h' : Rel i v' p x' y) :
    x = x' := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp only [Rel] at h h'
  · exact rule_inj_one v v' p x x' y hn hn' h h'
  · exact rule_inj_two v v' p x x' y h h'
  · exact rule_inj_three v v' p x x' y h h'
  · exact rule_inj_four v v' p x x' y h h'
  · exact rule_inj_five v v' p x x' y h h'
  · exact rule_inj_six v v' p x x' y h h'
  · exact rule_inj_seven v v' p x x' y hn hn' h h'
  · exact rule_inj_eight v v' p x x' y h h'
  · exact rule_inj_nine v v' p x x' y h h'

end MMN.Rules
