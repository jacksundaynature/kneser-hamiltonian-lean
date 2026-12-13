import MMNPart

/-! Fixed symbol, pattern, and relation definitions for the nine connector rules. -/

namespace MMN.Rules

open KneserW KneserFactor MMN.Part Fin.CommRing

inductive Sym
  | one
  | zero
  | free
  deriving DecidableEq, Repr

variable {n : ℕ} [NeZero n]

/-- Symbol at position `j`. -/
noncomputable def symAt (x : Finset (Fin n)) (j : Fin n) : Sym := by
  classical
  exact if j ∈ x then .one else if j ∈ fac x then .zero else .free

/-- The symbol string of `x`. -/
noncomputable def sym (x : Finset (Fin n)) : List Sym := List.ofFn (symAt x)

def dk (u : List Bool) : List Sym := u.map fun b => if b then Sym.one else Sym.zero
def O (m : ℕ) : List Sym := List.replicate m Sym.one
def Z (m : ℕ) : List Sym := List.replicate m Sym.zero
def F (m : ℕ) : List Sym := List.replicate m Sym.free

/-- `1^b 0^b` as a Dyck word. -/
def bb (b : ℕ) : List Bool := List.replicate b true ++ List.replicate b false

/-- `ℓ = n - 2k`, the number of unmatched zeros. -/
def ell (x : Finset (Fin n)) : ℕ := n - 2 * x.card

/-- Some index in `[lo, hi)` of the string rotated by `r` is at position `p`. -/
def hits (p : Fin n) (r lo hi : ℕ) : Prop := ∃ j, lo ≤ j ∧ j < hi ∧ ((r + j : ℕ) : Fin n) = p

/-- Nonempty Dyck word (`D⁺`). -/
def Dp (u : List Bool) : Prop := IsDyck u ∧ u ≠ []

/-- `(* - | ε)`. -/
def EndsF (t : List Sym) : Prop := t = [] ∨ t.getLast? = some Sym.free

/-- `ν(x) ≥ 3 ∧ v₂ < v₃`. -/
def V23 (x : Finset (Fin n)) : Prop := 3 ≤ nuV x ∧ vv x 2 < vv x 3

/-- The two images of α₂ / α₄ after the shifted block: `1 0 -` or `- 1 0`. -/
def var3 (v : Bool) : List Sym := if v then [.free, .one, .zero] else [.one, .zero, .free]

/-! ## The rules: `pat_i` (domain, with its parameters) and `img_i` (the image string) -/

/-- α₁: `u -̲ 1 0 -^{ℓ-2} -  ↦  u 0̲ - - -^{ℓ-2} 1`, `u ∈ D⁺`. -/
def pat1 (p : Fin n) (x : Finset (Fin n)) (r : ℕ) (u : List Bool) : Prop :=
  r < n ∧ Dp u ∧ (sym x).rotate r = dk u ++ [.free, .one, .zero] ++ F (ell x - 1) ∧
    hits p r u.length (u.length + 1)
def img1 (x : Finset (Fin n)) (u : List Bool) : List Sym :=
  dk u ++ [.zero, .free, .free] ++ F (ell x - 2) ++ [.one]

/-- α₂: `1 1^{a-1} 0̲^{a-1} 0̲ - - - *`, `ν ≥ 2`, `a = v₁` even. -/
def pat2 (p : Fin n) (x : Finset (Fin n)) (r a : ℕ) (t : List Sym) : Prop :=
  r < n ∧ 1 ≤ a ∧ (sym x).rotate r = [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 3 ++ t ∧
    hits p r a (2 * a) ∧ 2 ≤ nuV x ∧ a = vv x 1 ∧ a % 2 = 0
def img2 (v : Bool) (a : ℕ) (t : List Sym) : List Sym :=
  [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ var3 v ++ t

/-- α₃: `1 1^{a-1} 0̲^{a-1} 0̲ -^c - w - *`, `a = v₁` even, `c ≤ 1`, `w ∈ D⁺`. -/
def pat3 (p : Fin n) (x : Finset (Fin n)) (r a c : ℕ) (w : List Bool) (t : List Sym) : Prop :=
  r < n ∧ 1 ≤ a ∧
    (sym x).rotate r = [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F c ++ [.free] ++ dk w ++
      [.free] ++ t ∧
    hits p r a (2 * a) ∧ a = vv x 1 ∧ a % 2 = 0 ∧ c ≤ 1 ∧ Dp w
def img3 (a c : ℕ) (w : List Bool) (t : List Sym) : List Sym :=
  [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ F c ++ [.one] ++ dk w ++ [.zero] ++ t

/-- α₄: `1̲ 1̲^{a-1} 0^{a-1} 0 - - - -^c *`, `ν ≥ 2`, `a = v₁` odd, `a ≥ 3 ∨ c = ℓ - 3`. -/
def pat4 (p : Fin n) (x : Finset (Fin n)) (r a c : ℕ) (t : List Sym) : Prop :=
  r < n ∧ 1 ≤ a ∧
    (sym x).rotate r = [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 3 ++ F c ++ t ∧
    hits p r 0 a ∧ 2 ≤ nuV x ∧ a = vv x 1 ∧ a % 2 = 1 ∧ (3 ≤ a ∨ c = ell x - 3)
def img4 (v : Bool) (a c : ℕ) (t : List Sym) : List Sym :=
  [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ var3 v ++ F c ++ t

/-- α₅: `u 1̲ 1̲^{a-1} 0^{a-1} 0 -^c - w - (* - | ε)`, `a = v₁` odd, `a = 1 ∨ c ≤ 1`, `u ∈ D`,
`w ∈ D⁺`, and the two exclusions of eq. (alpha5) with `b = v₂`. -/
def pat5 (p : Fin n) (x : Finset (Fin n)) (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool)
    (t : List Sym) : Prop :=
  r < n ∧ IsDyck u ∧ 1 ≤ a ∧
    (sym x).rotate r = dk u ++ [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F c ++ [.free] ++
      dk w ++ [.free] ++ t ∧
    hits p r u.length (u.length + a) ∧ Dp w ∧ EndsF t ∧ a = vv x 1 ∧ a % 2 = 1 ∧ (a = 1 ∨ c ≤ 1) ∧
    ¬ (a = 1 ∧ c = 0 ∧ V23 x ∧ u = bb (vv x 2)) ∧
    (¬ (a = 1 ∧ V23 x ∧ w = bb (vv x 2)) ∨ (c = 0 ∧ w = [true, false]))
def img5 (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym) : List Sym :=
  dk u ++ [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ F c ++ [.one] ++ dk w ++ [.zero] ++ t

/-- α₆: `1 1^{b-1} 0^{b-1} 0 1̲ 0 - w - (* - | ε)`, `b = v₂ < v₃`, `w ∈ D⁺`. -/
def pat6 (p : Fin n) (x : Finset (Fin n)) (r b : ℕ) (w : List Bool) (t : List Sym) : Prop :=
  r < n ∧ 1 ≤ b ∧
    (sym x).rotate r = [.one] ++ O (b - 1) ++ Z (b - 1) ++ [.zero] ++ [.one, .zero, .free] ++
      dk w ++ [.free] ++ t ∧
    hits p r (2 * b) (2 * b + 1) ∧ Dp w ∧ EndsF t ∧ V23 x ∧ b = vv x 2
def img6 (b : ℕ) (w : List Bool) (t : List Sym) : List Sym :=
  [.free] ++ O (b - 1) ++ Z (b - 1) ++ [.free] ++ [.one, .zero, .one] ++ dk w ++ [.zero] ++ t

/-- α₇ (with erratum E1): `1̲ 0 -^c - 1^b 0^b -^e - w - *`, `b = v₂ < v₃`, `b ≥ 2 ∨ c ≥ 1`,
`w ∈ D⁺`. -/
def pat7 (p : Fin n) (x : Finset (Fin n)) (r c b e : ℕ) (w : List Bool) (t : List Sym) : Prop :=
  r < n ∧
    (sym x).rotate r = [.one, .zero] ++ F c ++ [.free] ++ O b ++ Z b ++ F e ++ [.free] ++ dk w ++
      [.free] ++ t ∧
    hits p r 0 1 ∧ Dp w ∧ V23 x ∧ b = vv x 2 ∧ (2 ≤ b ∨ 1 ≤ c)
def img7 (c b e : ℕ) (w : List Bool) (t : List Sym) : List Sym :=
  [.free, .free] ++ F c ++ [.free] ++ O b ++ Z b ++ F e ++ [.one] ++ dk w ++ [.zero] ++ t

/-- α₈: `u 1̲ 0 - -^c 1 1^{b-1} 0^{b-1} 0 -^e -`, `b = v₂ < v₃`, `b ≥ 2 ∨ c = 1`, `u ∈ D⁺`. -/
def pat8 (p : Fin n) (x : Finset (Fin n)) (r : ℕ) (u : List Bool) (c b e : ℕ) : Prop :=
  r < n ∧ Dp u ∧ 1 ≤ b ∧
    (sym x).rotate r = dk u ++ [.one, .zero, .free] ++ F c ++ [.one] ++ O (b - 1) ++ Z (b - 1) ++
      [.zero] ++ F e ++ [.free] ∧
    hits p r u.length (u.length + 1) ∧ V23 x ∧ b = vv x 2 ∧ (2 ≤ b ∨ c = 1)
def img8 (u : List Bool) (c b e : ℕ) : List Sym :=
  dk u ++ [.one, .zero, .zero] ++ F c ++ [.free] ++ O (b - 1) ++ Z (b - 1) ++ [.free] ++ F e ++
    [.one]

/-- α₉: `u 1̲ 0 -^c - - - 1 0 -^e -`, `ν ≥ 3`, `1 < v₃`, `u ∈ D⁺`. -/
def pat9 (p : Fin n) (x : Finset (Fin n)) (r : ℕ) (u : List Bool) (c e : ℕ) : Prop :=
  r < n ∧ Dp u ∧
    (sym x).rotate r = dk u ++ [.one, .zero] ++ F c ++ F 3 ++ [.one, .zero] ++ F e ++ [.free] ∧
    hits p r u.length (u.length + 1) ∧ 3 ≤ nuV x ∧ 1 < vv x 3
def img9 (u : List Bool) (c e : ℕ) : List Sym :=
  dk u ++ [.free, .free] ++ F c ++ [.one, .zero, .free] ++ [.one, .zero] ++ F e ++ [.free]

/-- `x ∈ X_i` (the domain of `α_i`). -/
def Pat (i : ℕ) (p : Fin n) (x : Finset (Fin n)) : Prop :=
  match i with
  | 1 => ∃ r u, pat1 p x r u
  | 2 => ∃ r a t, pat2 p x r a t
  | 3 => ∃ r a c w t, pat3 p x r a c w t
  | 4 => ∃ r a c t, pat4 p x r a c t
  | 5 => ∃ r u a c w t, pat5 p x r u a c w t
  | 6 => ∃ r b w t, pat6 p x r b w t
  | 7 => ∃ r c b e w t, pat7 p x r c b e w t
  | 8 => ∃ r u c b e, pat8 p x r u c b e
  | 9 => ∃ r u c e, pat9 p x r u c e
  | _ => False

/-- `y = α_i(x)` (variant `v` for `i ∈ {2, 4}`): some decomposition of `sym x` matches rule `i`
and `sym y`, rotated the same way, is the image string. -/
def Rel (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n)) : Prop :=
  match i with
  | 1 => ∃ r u, pat1 p x r u ∧ (sym y).rotate r = img1 x u
  | 2 => ∃ r a t, pat2 p x r a t ∧ (sym y).rotate r = img2 v a t
  | 3 => ∃ r a c w t, pat3 p x r a c w t ∧ (sym y).rotate r = img3 a c w t
  | 4 => ∃ r a c t, pat4 p x r a c t ∧ (sym y).rotate r = img4 v a c t
  | 5 => ∃ r u a c w t, pat5 p x r u a c w t ∧ (sym y).rotate r = img5 u a c w t
  | 6 => ∃ r b w t, pat6 p x r b w t ∧ (sym y).rotate r = img6 b w t
  | 7 => ∃ r c b e w t, pat7 p x r c b e w t ∧ (sym y).rotate r = img7 c b e w t
  | 8 => ∃ r u c b e, pat8 p x r u c b e ∧ (sym y).rotate r = img8 u c b e
  | 9 => ∃ r u c e, pat9 p x r u c e ∧ (sym y).rotate r = img9 u c e
  | _ => False


end MMN.Rules
