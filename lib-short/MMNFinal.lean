import MMNFinalStep
import MMNFinalNodup
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing
theorem kneser_ham (hFV : FlipVertex) (hO2 : O2) (hO3 : O3) :
    ∀ n k : ℕ, 1 ≤ k → 2 * k + 3 ≤ n → (KneserFactor.kneser n k).IsHamiltonian := fun n k hk hn => by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨σ, hσf, _⟩ := exists_factor k hk (by omega : 2 * k < n)
  exact MMN.kneser_ham_of_connectors hk (by omega) σ hσf (U k 0) (U_hU hk hn 0) _ (by simpa using U_nodup hk hn 0) (MMN.Top.reach_sv hk (by omega) _ (step hFV hO2 hO3 hk hn σ hσf))
end MMN.Final
