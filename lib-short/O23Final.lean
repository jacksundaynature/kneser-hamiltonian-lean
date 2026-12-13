import O23N8
import MMNFinalN8
namespace MMN.Final
theorem kneser_hamiltonian :
    ∀ n k : ℕ, 1 ≤ k → 2 * k + 3 ≤ n → (KneserFactor.kneser n k).IsHamiltonian :=
  kneser_ham flipVertex (MMN.O23.O23_of MMN.O23.n8In).1 (MMN.O23.O23_of MMN.O23.n8In).2
end MMN.Final
