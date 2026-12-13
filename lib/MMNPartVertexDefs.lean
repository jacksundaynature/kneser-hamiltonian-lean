import MMNPartDefs

namespace MMN.Part
open KneserW KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]

def psiX (x : Finset (Fin n)) : List ℕ := psi (Vl (MMN.word x))

def nuV (x : Finset (Fin n)) : ℕ := gap (MMN.word x) 0

def vv (x : Finset (Fin n)) (j : ℕ) : ℕ := (Vl (MMN.word x)).getD (nuV x - j) 0

end MMN.Part
