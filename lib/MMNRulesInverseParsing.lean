import MMNRulesUnique234
import MMNRulesCutInverse

/-! Reverse parsing of the nonempty donor mountain and of the added hill. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem prevFree_leading (x : Finset (Fin n)) (p : Fin n) (r j : ℕ) (A B : List Sym)
    (he : (sym x).rotate r = Sym.free :: (A ++ Sym.free :: B)) (ha : Sym.free ∉ A)
    (hj : j ≤ A.length) (hp : ((r + j : ℕ) : Fin n) = p) : PrevFree x p j := by
  constructor
  · have hpos : p - (j : Fin n) = (r : Fin n) := by rw [← hp, Nat.cast_add]; simp
    rw [hpos]
    have hh := symbol_get x r _ he 0 (by simp)
    simpa using hh
  · intro e hei hf
    have hpos : p - (e : Fin n) = ((r + (j - e) : ℕ) : Fin n) := by
      rw [← hp, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : e ≤ j)]
      ring
    rw [hpos] at hf
    have hk : j - e - 1 < A.length := by omega
    have hh := symbol_get x r _ he ((j - e - 1) + 1) (by simp; omega)
    simp only [List.getElem_cons_succ, List.getElem_append_left hk] at hh
    have hi : r + (j - e - 1 + 1) = r + (j - e) := by omega
    rw [hi] at hh
    have hm : (A[j - e - 1]'hk) ∈ A := List.getElem_mem hk
    have heq := hh
    exact ha (by rw [← heq, hf] at hm; exact hm)

theorem leading_free_anchor (x : Finset (Fin n)) (p : Fin n) (r r' : ℕ)
    (A A' B B' : List Sym) (hr : r < n) (hr' : r' < n)
    (he : (sym x).rotate r = Sym.free :: (A ++ Sym.free :: B))
    (he' : (sym x).rotate r' = Sym.free :: (A' ++ Sym.free :: B'))
    (ha : Sym.free ∉ A) (ha' : Sym.free ∉ A')
    (j j' : ℕ) (hj : j ≤ A.length) (hj' : j' ≤ A'.length)
    (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) :
    r = r' ∧ A = A' ∧ B = B' := by
  have hje := prevFree_unique x p j j' (prevFree_leading x p r j A B he ha hj hp)
    (prevFree_leading x p r' j' A' B' he' ha' hj' hp')
  have hrfin : (r : Fin n) = (r' : Fin n) := by
    apply add_right_cancel (b := (j : Fin n))
    simpa only [← hje, Nat.cast_add] using hp.trans hp'.symm
  have hrr : r = r' := by
    have hh := congrArg Fin.val hrfin
    simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using hh
  subst r'
  refine ⟨rfl, ?_⟩
  apply delimiter_unique A A' B B' ha ha'
  simpa using he.symm.trans he'

theorem hill_prefix_unique (u u' : List Bool) (t t' : List Sym) (hu : IsDyck u) (hu' : IsDyck u')
    (he : Sym.one :: (dk u ++ Sym.zero :: t) = Sym.one :: (dk u' ++ Sym.zero :: t')) :
    u = u' ∧ t = t' := by
  have hh := congrArg readBits he
  simp only [readBits_cons, readBits_append, readBits_dk] at hh
  have hb : u ++ false :: readBits t = u' ++ false :: readBits t' := by simpa using hh
  have hl1 := dyck_boundary_length u u' (readBits t) (false :: readBits t') hu.1 hu' hb
  have hl2 := dyck_boundary_length u' u (readBits t') (false :: readBits t) hu'.1 hu hb.symm
  have hl : u.length = u'.length := by omega
  have huu : u = u' := by
    have hh := congrArg (List.take u.length) hb
    simpa [hl] using hh
  subst u'
  exact ⟨rfl, by simpa using he⟩

end MMN.Rules

namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem donor_anchor (y : Finset (Fin n)) (p : Fin n) (r r' a a' : ℕ) (B B' : List Sym)
    (hr : r < n) (hr' : r' < n) (ha : 1 ≤ a) (ha' : 1 ≤ a')
    (he : (sym y).rotate r = Sym.free :: (dk (bb (a-1)) ++ Sym.free :: B))
    (he' : (sym y).rotate r' = Sym.free :: (dk (bb (a'-1)) ++ Sym.free :: B'))
    (j j' : ℕ) (hj : j ≤ 2 * (a-1)) (hj' : j' ≤ 2 * (a'-1))
    (hp : ((r+j : ℕ) : Fin n) = p) (hp' : ((r'+j' : ℕ) : Fin n) = p) :
    r = r' ∧ a = a' ∧ B = B' := by
  obtain ⟨hrr, hA, hB⟩ := leading_free_anchor y p r r' _ _ B B' hr hr' he he'
    (free_not_mem_dk _) (free_not_mem_dk _) j j'
    (by simpa [dk, bb, two_mul] using hj) (by simpa [dk, bb, two_mul] using hj') hp hp'
  have hh := congrArg List.length hA
  simp only [dk, bb, List.length_map, List.length_append, List.length_replicate] at hh
  exact ⟨hrr, by omega, hB⟩

theorem hit_sub (p : Fin n) (r j d : ℕ) (hd : d ≤ j) (hp : ((r+j : ℕ) : Fin n) = p) :
    ((r+(j-d) : ℕ) : Fin n) = p - (d : Fin n) := by
  rw [← hp, Nat.cast_add, Nat.cast_add, Nat.cast_sub hd]
  ring

theorem var3_tail_unique (v v' : Bool) (t t' : List Sym)
    (he : var3 v ++ t = var3 v' ++ t') : t = t' := by
  cases v <;> cases v' <;> simpa [var3] using he

end MMN.Rules
