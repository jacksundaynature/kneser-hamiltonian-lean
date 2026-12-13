import MMNRulesParsing

/-! A backward free separator anchors patterns with a variable Dyck prefix. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem prevFree_prefix (x : Finset (Fin n)) (p : Fin n) (r j : ℕ) (A B : List Sym)
    (he : (sym x).rotate r = A ++ .free :: B) (ha : Sym.free ∉ A)
    (hlast : (A ++ .free :: B).getLast? = some .free)
    (hj : j < A.length) (hp : ((r + j : ℕ) : Fin n) = p) : PrevFree x p (j + 1) := by
  have hl : (A ++ .free :: B).length = n := by rw [← he]; simp
  have hn0 : 0 < n := Nat.pos_of_neZero n
  have hpos : p - ((j + 1 : ℕ) : Fin n) = ((r + (n - 1) : ℕ) : Fin n) := by
    calc
      p - ((j + 1 : ℕ) : Fin n) = (r : Fin n) - 1 := by rw [← hp]; push_cast; ring
      _ = (r : Fin n) + ((n - 1 : ℕ) : Fin n) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        simp [sub_eq_add_neg]
      _ = ((r + (n - 1) : ℕ) : Fin n) := by push_cast; rfl
  constructor
  · rw [hpos, symbol_get x r _ he (n - 1) (by omega)]
    rw [List.getLast?_eq_getElem?, hl, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  · intro e he' hf
    have hje : j - e < A.length := by omega
    have hpos' : p - (e : Fin n) = ((r + (j - e) : ℕ) : Fin n) := by
      rw [← hp, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : e ≤ j)]
      ring
    rw [hpos'] at hf
    have hh := symbol_get x r _ he (j - e) (by simp; omega)
    rw [List.getElem_append_left hje] at hh
    exact ha (by rw [← hf, hh]; exact List.getElem_mem hje)

/-- A free symbol immediately before a delimiter-free marked prefix fixes the rotation. -/
theorem anchor_last_free (x : Finset (Fin n)) (p : Fin n) (r r' : ℕ)
    (A A' B B' : List Sym) (hr : r < n) (hr' : r' < n)
    (he : (sym x).rotate r = A ++ .free :: B) (he' : (sym x).rotate r' = A' ++ .free :: B')
    (ha : Sym.free ∉ A) (ha' : Sym.free ∉ A')
    (hlast : (A ++ .free :: B).getLast? = some .free)
    (hlast' : (A' ++ .free :: B').getLast? = some .free)
    (j j' : ℕ) (hj : j < A.length) (hj' : j' < A'.length)
    (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) : r = r' := by
  have hh := prevFree_unique x p _ _ (prevFree_prefix x p r j A B he ha hlast hj hp)
    (prevFree_prefix x p r' j' A' B' he' ha' hlast' hj' hp')
  have hje : j = j' := by omega
  have hfin : (r : Fin n) = (r' : Fin n) := by
    apply add_right_cancel (b := (j : Fin n))
    simpa only [← hje, Nat.cast_add] using hp.trans hp'.symm
  have hv := congrArg Fin.val hfin
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using hv

theorem last_free_of_EndsF (A t : List Sym) (ht : EndsF t) :
    (A ++ [Sym.free] ++ t).getLast? = some Sym.free := by
  rcases ht with rfl | ht
  · rw [List.append_nil, List.getLast?_append]; simp
  · rw [List.getLast?_append, ht]; simp

/-- Moving one free symbol from the end to the start of a free run changes nothing. -/
theorem F_snoc (m : ℕ) : F m ++ [.free] = .free :: F m := by
  change List.replicate m Sym.free ++ [Sym.free] = Sym.free :: List.replicate m Sym.free
  rw [← List.replicate_succ', List.replicate_succ]

end MMN.Rules
