import O23N8
import MMNFinalN8

/-! # Hamiltonicity of the Kneser graphs, unconditionally

`MMN.Final.kneser_ham` with its three inputs proved: `FlipVertex` (N8, `MMN.Final.flipVertex`) and
`O2`, `O3` (`MMN.O23.O23`). -/

namespace MMN.Final

theorem kneser_hamiltonian :
    ∀ n k : ℕ, 1 ≤ k → 2 * k + 3 ≤ n → (KneserFactor.kneser n k).IsHamiltonian :=
  kneser_ham flipVertex MMN.O23.O23.1 MMN.O23.O23.2

end MMN.Final

#print axioms MMN.Final.kneser_hamiltonian
