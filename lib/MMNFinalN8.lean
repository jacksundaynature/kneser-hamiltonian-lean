import MMNFinal
import MMNFlipVertex

/-! The final assembly with flip-vertex (order N8) proved: only the orbit statements O2, O3 remain
as hypotheses. -/

namespace MMN.Final

theorem kneser_ham_of_O23 (hO2 : O2) (hO3 : O3) :
    ∀ n k : ℕ, 1 ≤ k → 2 * k + 3 ≤ n → (KneserFactor.kneser n k).IsHamiltonian :=
  kneser_ham flipVertex hO2 hO3

end MMN.Final

#print axioms MMN.Final.kneser_ham_of_O23
