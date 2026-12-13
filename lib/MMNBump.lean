import MMNTranslate

/-! Exact matching of a consecutive run of ones followed by equally many zeros.
No hypotheses on the other positions are needed. -/
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]

def Bump (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  (∀ j < a, st + (j : Fin n) ∈ x) ∧
  (∀ j < a, st + ((a+j : ℕ) : Fin n) ∉ x)

theorem Bump.wsum {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (t : ℕ) (ht : t ≤ 2*a) :
    wsum x st t = if t ≤ a then (t : ℤ) else 2*(a : ℤ)-t := by
  induction t with
  | zero => simp [wsum_zero]
  | succ t ih =>
    rw [wsum_succ, ih (by omega)]
    by_cases hta : t < a
    · have hm := h.1 t hta
      simp only [sgn, if_pos hm, if_pos (by omega : t ≤ a),
        if_pos (by omega : t+1 ≤ a), Nat.cast_add, Nat.cast_one]
    · have hn := h.2 (t-a) (by omega)
      rw [Nat.add_sub_cancel' (by omega : a ≤ t)] at hn
      simp only [sgn, if_neg hn, if_neg (by omega : ¬ t+1 ≤ a)]
      split_ifs <;> push_cast <;> omega

theorem Bump.ret {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (ha : 0 < a) : ret x st = 2*a := by
  apply ret_eq_of x st (2*a) (by omega)
  · rw [h.wsum _ le_rfl, if_neg (by omega : ¬ 2*a ≤ a)]
    push_cast
    ring
  · intro t ht hta
    rw [h.wsum t (by omega)]
    split_ifs <;> omega

/-- The tail of a mountain is itself a mountain, beginning within its up-run. -/
theorem Bump.tail {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (j : ℕ) (hj : j < a) :
    Bump x (a-j) (st + (j : Fin n)) := by
  constructor
  · intro r hr
    simpa only [add_assoc, ← Nat.cast_add] using h.1 (j+r) (by omega)
  · intro r hr
    have hh := h.2 r (by omega)
    have he : j + (a-j+r) = a+r := by omega
    simpa only [add_assoc, ← Nat.cast_add, he] using hh

theorem Bump.mate {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (j : ℕ) (hj : j < a) :
    mate x (st + (j : Fin n)) = st + ((a+(a-1-j) : ℕ) : Fin n) := by
  have hr := (h.tail j hj).ret (by omega)
  simp only [KneserFactor.mate, hr, add_assoc, ← Nat.cast_add]
  congr 2
  omega

/-- The zero half of a mountain is precisely the set of mates of its one half. -/
theorem Bump.zeros_mem_fac {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (j : ℕ) (hj : j < a) :
    st + ((a+j : ℕ) : Fin n) ∈ fac x := by
  classical
  have hi : a-1-j < a := by omega
  have hm := h.mate (a-1-j) hi
  have he : a-1-(a-1-j) = j := by omega
  rw [he] at hm
  exact Finset.mem_image.mpr ⟨_,h.1 _ hi,hm⟩

#print axioms Bump.wsum
#print axioms Bump.ret
#print axioms Bump.tail
#print axioms Bump.mate
#print axioms Bump.zeros_mem_fac
end MMN.Flip
