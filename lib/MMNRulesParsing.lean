import MMNRulesOne
import MMNRulesGoodCut

/-! Canonical anchors and delimiter parsing for the cyclic rule strings. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- The first delimiter determines a prefix containing no delimiter. -/
theorem delimiter_unique (A B X Y : List Sym) (hA : Sym.free ∉ A) (hB : Sym.free ∉ B)
    (h : A ++ .free :: X = B ++ .free :: Y) : A = B ∧ X = Y := by
  have hab : A = B := by
    rcases List.append_eq_append_iff.mp h with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
    · cases C with
      | nil => simpa using h1.symm
      | cons c C =>
        have hc : c = .free := by simpa using (congrArg List.head? h2).symm
        subst c
        exact False.elim (hB (by rw [h1]; simp))
    · cases C with
      | nil => simpa using h1
      | cons c C =>
        have hc : c = .free := by simpa using (congrArg List.head? h2).symm
        subst c
        exact False.elim (hA (by rw [h1]; simp))
  refine ⟨hab, ?_⟩
  rw [hab] at h
  simpa using List.append_cancel_left h

theorem symbol_get (x : Finset (Fin n)) (r : ℕ) (L : List Sym)
    (he : (sym x).rotate r = L) (j : ℕ) (hj : j < L.length) :
    symAt x ((r + j : ℕ) : Fin n) = L[j] := by
  have hl : L.length = n := by rw [← he]; simp
  have hjn : j < n := by omega
  have hr : (sym x).rotate (r : Fin n).val = (sym x).rotate r := by
    simpa only [Fin.val_natCast, sym_length] using List.rotate_mod (sym x) r
  have hh := congrArg (fun l => l[j]?) (hr.trans he)
  rw [sym_rotate] at hh
  have hh' : symAt x ((r : Fin n) + ⟨j, hjn⟩) = L[j] := by
    simpa [List.getElem?_ofFn, List.getElem?_eq_getElem hj, hjn] using hh
  rw [Nat.cast_add]
  have hjc : (j : Fin n) = ⟨j, hjn⟩ := by ext; simp [Nat.mod_eq_of_lt hjn]
  rw [hjc]
  exact hh'

def NextFree (x : Finset (Fin n)) (p : Fin n) (d : ℕ) : Prop :=
  symAt x (p + (d : Fin n)) = .free ∧ ∀ e < d, symAt x (p + (e : Fin n)) ≠ .free

def PrevFree (x : Finset (Fin n)) (p : Fin n) (d : ℕ) : Prop :=
  symAt x (p - (d : Fin n)) = .free ∧ ∀ e < d, symAt x (p - (e : Fin n)) ≠ .free

theorem nextFree_unique (x : Finset (Fin n)) (p : Fin n) (d e : ℕ)
    (hd : NextFree x p d) (he : NextFree x p e) : d = e := by
  by_contra hh
  rcases lt_or_gt_of_ne hh with h | h
  · exact he.2 d h hd.1
  · exact hd.2 e h he.1

theorem prevFree_unique (x : Finset (Fin n)) (p : Fin n) (d e : ℕ)
    (hd : PrevFree x p d) (he : PrevFree x p e) : d = e := by
  by_contra hh
  rcases lt_or_gt_of_ne hh with h | h
  · exact he.2 d h hd.1
  · exact hd.2 e h he.1

theorem nextFree_prefix (x : Finset (Fin n)) (p : Fin n) (r j : ℕ) (A B : List Sym)
    (he : (sym x).rotate r = A ++ .free :: B) (ha : Sym.free ∉ A)
    (hj : j < A.length) (hp : ((r + j : ℕ) : Fin n) = p) : NextFree x p (A.length - j) := by
  have hpos : p + ((A.length - j : ℕ) : Fin n) = ((r + A.length : ℕ) : Fin n) := by
    rw [← hp, ← Nat.cast_add]
    congr 1
    omega
  constructor
  · rw [hpos]
    have hh := symbol_get x r _ he A.length (by simp)
    simpa using hh
  · intro e he' hf
    have hje : j + e < A.length := by omega
    have hpos' : p + (e : Fin n) = ((r + (j + e) : ℕ) : Fin n) := by rw [← hp]; push_cast; ring
    rw [hpos'] at hf
    have hh := symbol_get x r _ he (j + e) (by simp; omega)
    rw [List.getElem_append_left hje] at hh
    exact ha (by rw [← hf, hh]; exact List.getElem_mem hje)

/-- Same-length delimiter-free prefixes with a marked internal position have the same rotation. -/
theorem anchor_fixed_length (x : Finset (Fin n)) (p : Fin n) (r r' : ℕ)
    (A A' B B' : List Sym) (hr : r < n) (hr' : r' < n)
    (he : (sym x).rotate r = A ++ .free :: B) (he' : (sym x).rotate r' = A' ++ .free :: B')
    (ha : Sym.free ∉ A) (ha' : Sym.free ∉ A') (hl : A.length = A'.length)
    (j j' : ℕ) (hj : j < A.length) (hj' : j' < A'.length)
    (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) : r = r' := by
  have hh := nextFree_unique x p _ _ (nextFree_prefix x p r j A B he ha hj hp)
    (nextFree_prefix x p r' j' A' B' he' ha' hj' hp')
  have hje : j = j' := by omega
  have hfin : (r : Fin n) = (r' : Fin n) := by
    apply add_right_cancel (b := (j : Fin n))
    simpa only [← hje, Nat.cast_add] using hp.trans hp'.symm
  have hv := congrArg Fin.val hfin
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using hv

end MMN.Rules
