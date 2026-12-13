import MMNConn
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
def hAt (l : List Bool) (t : ℕ) : ℤ := ht (l.take t)
def maxH (l : List Bool) : ℕ :=
  ((List.range (l.length + 1)).map fun t => (hAt l t).toNat).foldr max 0
def peak (l : List Bool) : ℕ :=
  ((List.range (l.length + 1)).find? fun t => decide (hAt l t = (maxH l : ℤ))).getD 0
def lastUp (l : List Bool) (lev : ℕ) : ℕ :=
  (((List.range (peak l)).filter fun t =>
      l.getD t false && decide (hAt l (t + 1) = (lev : ℤ))).getLast?).getD 0
def lastDown (l : List Bool) (lev : ℕ) : ℕ :=
  (((List.range l.length).filter fun t =>
      decide (peak l ≤ t) && !(l.getD t true) && decide (hAt l t = (lev : ℤ))).getLast?).getD 0
def seg (l : List Bool) (a b : ℕ) : List Bool := (l.drop a).take (b - a)
def hills (l : List Bool) : List (ℕ × List Bool) :=
  let zs := (List.range (l.length + 1)).filter fun t => decide (hAt l t = 0)
  (zs.zip zs.tail).map fun ab => (ab.1, seg l ab.1 ab.2)
structure Gl where
  A : List ℕ
  B : List ℕ
deriving DecidableEq, Repr
def Gl.shift (o : ℕ) (g : Gl) : Gl := ⟨g.A.map (o + ·), g.B.map (o + ·)⟩
def Gl.speed (g : Gl) : ℕ := g.A.length
def gammaF : ℕ → List Bool → List Gl
  | 0, _ => []
  | fuel + 1, l => (hills l).flatMap fun oh =>
      let h := oh.2
      let H := maxH h
      let A := (List.range H).map fun j => lastUp h (j + 1)
      let B := (List.range H).reverse.map fun j => lastDown h (j + 1)
      let bul := (A.zip A.tail).flatMap fun ab =>
        (gammaF fuel (seg h (ab.1 + 1) ab.2)).map (Gl.shift (ab.1 + 1))
      let den := (B.zip B.tail).flatMap fun ab =>
        (gammaF fuel ((seg h (ab.1 + 1) ab.2).map not)).map (Gl.shift (ab.1 + 1))
      let top := (gammaF fuel ((seg h (peak h) (B.headD 0)).map not)).map (Gl.shift (peak h))
      (⟨A, B⟩ :: (bul ++ den ++ top)).map (Gl.shift oh.1)
def gamma (D : List Bool) : List Gl := gammaF (D.length + 1) D
variable {n : ℕ} [NeZero n]
noncomputable def cut0 (x : Finset (Fin n)) : Fin n := by
  classical
  exact if h : ∃ c, c ∉ x ∧ c ∉ fac x then Classical.choose h else 0
def isSep (L : List Bool) (t : ℕ) : Bool :=
  (List.range (t + 1)).all fun t' => decide (hAt L (t + 1) < hAt L t')
def blocks (L : List Bool) : List (ℕ × List Bool) :=
  let s := (List.range L.length).filter (isSep L) ++ [L.length]
  (s.zip s.tail).map fun ab => (ab.1 + 1, seg L (ab.1 + 1) ab.2)
structure GlV (n : ℕ) where
  A : List (Fin n)
  B : List (Fin n)
def GlV.speed (g : GlV n) : ℕ := g.A.length
noncomputable def gliders (x : Finset (Fin n)) : List (GlV n) :=
  let c := cut0 x
  (blocks ((word x).rotate c.val)).flatMap fun oD =>
    (gamma oD.2).map fun g =>
      ⟨g.A.map fun a => c + ((oD.1 + a : ℕ) : Fin n), g.B.map fun b => c + ((oD.1 + b : ℕ) : Fin n)⟩
noncomputable def vmin (x : Finset (Fin n)) : ℕ :=
  ((gliders x).map GlV.speed).foldr (fun a b => if b = 0 then a else min a b) 0
end MMN.Glider
