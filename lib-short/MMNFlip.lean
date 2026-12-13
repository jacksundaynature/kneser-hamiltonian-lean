import MMNMinimumCorrespondence
import N8Step
namespace MMN.Flip
open KneserFactor KneserW Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem flip_vertex {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n) (x : Finset (Fin n))
    (hx : x.card = k) (p : Fin n) (h2 : 2 ≤ nu x) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) := by
  have hxroom : 2*x.card < n := by omega
  apply flip_vertex_of_slowSteps x hxroom (by omega) ?_ p
  intro t
  have ht : 2*(fac^[t] x).card < n := by
    rw [card_iterate_fac x hxroom]; exact hxroom
  have hp : 0 < (fac^[t] x).card := by
    rw [card_iterate_fac x hxroom, hx]; omega
  exact slowStep_of_minimumForward _ ht hp (MMN.N8Step.minimum_forward _ ht hp)
end MMN.Flip
