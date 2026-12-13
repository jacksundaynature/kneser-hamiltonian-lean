import MMNConn
import MMNGliderAll

namespace MMN.Part

open KneserW KneserFactor Fin.CommRing

/-- Number of gliders of speed `> s`. -/
def gap (y : List Bool) (s : ℕ) : ℕ := Q s y - Q (s + 1) y

/-- The speed multiset, non-increasing: entry `i` = number of levels `s` with `i < gap y s`. -/
def Vl (y : List Bool) : List ℕ :=
  (List.range (gap y 0)).map fun i => ((List.range y.length).filter fun s => decide (i < gap y s)).length

/-- `ψ`: sort non-increasingly. -/
def psi (V : List ℕ) : List ℕ := V.mergeSort fun a b => decide (b ≤ a)

/-- Sort non-decreasingly (`v₁ ≤ v₂ ≤ ⋯`). -/
def asc (V : List ℕ) : List ℕ := V.mergeSort fun a b => decide (a ≤ b)

/-- Move one unit from an element `a + 1` to an element `b` (drop zeros). -/
def mv (V : List ℕ) (a b : ℕ) : List ℕ :=
  (((V.erase (a + 1)).erase b) ++ [a, b + 1]).filter fun v => decide (0 < v)

/-- `q` is a number partition of `k`. -/
def IsPart (k : ℕ) (q : List ℕ) : Prop := q.Pairwise (· ≥ ·) ∧ (∀ v ∈ q, 0 < v) ∧ q.sum = k

/-- Strict lexicographic order. -/
def PLT (p q : List ℕ) : Prop := List.Lex (· < ·) p q

/-- `q ▷ p ⊞ 1`: a partition of `k` lies strictly between `p` and `q`. -/
def Gap2 (k : ℕ) (p q : List ℕ) : Prop := ∃ r, IsPart k r ∧ PLT p r ∧ PLT r q

/-- `q = p ⊞ 1`: `p ◁ q` and no partition of `k` lies strictly between them. -/
def Succ (k : ℕ) (p q : List ℕ) : Prop := PLT p q ∧ ∀ r, IsPart k r → ¬ (PLT p r ∧ PLT r q)

/-- Height of a Dyck word: the number of rounds of `10`-deletion after which it is still nonempty. -/
def hgt (u : List Bool) : ℕ :=
  ((List.range (u.length + 1)).filter fun s => decide (r10^[s] u ≠ [])).length


end MMN.Part
