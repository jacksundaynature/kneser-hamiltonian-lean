import MMNConn
import MMNGliderAll
namespace MMN.Part
open KneserW
def gap (y : List Bool) (s : ℕ) : ℕ := Q s y - Q (s + 1) y
def Vl (y : List Bool) : List ℕ :=
  (List.range (gap y 0)).map fun i => ((List.range y.length).filter fun s => decide (i < gap y s)).length
def psi (V : List ℕ) : List ℕ := V.mergeSort fun a b => decide (b ≤ a)
def asc (V : List ℕ) : List ℕ := V.mergeSort fun a b => decide (a ≤ b)
def mv (V : List ℕ) (a b : ℕ) : List ℕ :=
  (((V.erase (a + 1)).erase b) ++ [a, b + 1]).filter fun v => decide (0 < v)
def IsPart (k : ℕ) (q : List ℕ) : Prop := q.Pairwise (· ≥ ·) ∧ (∀ v ∈ q, 0 < v) ∧ q.sum = k
def PLT (p q : List ℕ) : Prop := List.Lex (· < ·) p q
def Gap2 (k : ℕ) (p q : List ℕ) : Prop := ∃ r, IsPart k r ∧ PLT p r ∧ PLT r q
def Succ (k : ℕ) (p q : List ℕ) : Prop := PLT p q ∧ ∀ r, IsPart k r → ¬ (PLT p r ∧ PLT r q)
def hgt (u : List Bool) : ℕ :=
  ((List.range (u.length + 1)).filter fun s => decide (r10^[s] u ≠ [])).length
end MMN.Part
