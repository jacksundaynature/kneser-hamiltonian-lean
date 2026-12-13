import MMNFinalStep
import MMNFinalNodup

/-!
# Conditional Hamiltonicity assembly

All N12 proof bodies are supplied. The unfinished N10 obligations are isolated
in MMNDisjPending; their axiom dependencies are reported by the checks below.
FlipVertex, O2, and O3 remain explicit hypotheses, exactly as in the work order.
-/
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing

/-- T12.5, assembled from the connector interface and lexicographic progress. -/
theorem kneser_ham (hFV : FlipVertex) (hO2 : O2) (hO3 : O3) :
    ∀ n k : ℕ, 1 ≤ k → 2 * k + 3 ≤ n → (KneserFactor.kneser n k).IsHamiltonian := by
  intro n k hk hn
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨σ, hσf, _⟩ := exists_factor k hk (by omega : 2 * k < n)
  apply MMN.kneser_ham_of_connectors hk (by omega) σ hσf (U k 0)
    (U_hU hk hn 0) (n - 2*k + 2)
  · simpa only [Fin.val_zero, Nat.zero_add] using U_nodup hk hn (0 : Fin n)
  · exact MMN.Top.reach_sv hk (by omega) _ (step hFV hO2 hO3 hk hn σ hσf)

end MMN.Final

#print axioms MMN.Final.alpha_rel
#print axioms MMN.Final.U_hU
#print axioms MMN.Final.U_nodup
#print axioms MMN.Final.step
#print axioms MMN.Final.kneser_ham
