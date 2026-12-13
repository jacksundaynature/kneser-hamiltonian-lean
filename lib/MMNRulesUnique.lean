import MMNRulesUnique5
import MMNRulesUnique67
import MMNRulesUnique89

/-! All nine rule images are independent of their displayed decomposition. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- **T9.2 (well-defined).** All decompositions of `x` that match rule `i` give the same image. -/
theorem rule_unique (i : ℕ) (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : Rel i v p x y) (h' : Rel i v p x y') : y = y' := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp only [Rel] at h h'
  · exact rule_unique_one v p x y y' hn h h'
  · exact rule_unique_two v p x y y' h h'
  · exact rule_unique_three v p x y y' h h'
  · exact rule_unique_four v p x y y' h h'
  · exact rule_unique_five v p x y y' h h'
  · exact rule_unique_six v p x y y' h h'
  · exact rule_unique_seven v p x y y' hn h h'
  · exact rule_unique_eight v p x y y' h h'
  · exact rule_unique_nine v p x y y' h h'

end MMN.Rules
