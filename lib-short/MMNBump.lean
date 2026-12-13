import MMNTranslate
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
    · simp [sgn, h.1 t hta]; omega
    · have hn := h.2 (t-a) (by omega)
      rw [Nat.add_sub_cancel' (by omega : a ≤ t)] at hn
      simp [sgn, hn]; omega
theorem Bump.ret {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (ha : 0 < a) : ret x st = 2*a := ret_eq_of x st (2*a) (by omega) (by simp [h.wsum _ le_rfl]; omega)
  fun t ht hta => by rw [h.wsum t (by omega)]; split_ifs <;> omega
theorem Bump.tail {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (j : ℕ) (hj : j < a) :
    Bump x (a-j) (st + (j : Fin n)) := ⟨fun r hr => by simpa only [add_assoc, ← Nat.cast_add] using h.1 (j+r) (by omega),
  fun r hr => by simpa only [add_assoc, ← Nat.cast_add, show j + (a-j+r) = a+r by omega] using h.2 r (by omega)⟩
theorem Bump.mate {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (j : ℕ) (hj : j < a) :
    mate x (st + (j : Fin n)) = st + ((a+(a-1-j) : ℕ) : Fin n) := by
  simp only [KneserFactor.mate, (h.tail j hj).ret (by omega), add_assoc, ← Nat.cast_add]
  congr 2
  omega
theorem Bump.zeros_mem_fac {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (j : ℕ) (hj : j < a) :
    st + ((a+j : ℕ) : Fin n) ∈ fac x := Finset.mem_image.mpr ⟨_, h.1 _ (by omega : a-1-j < a), by rw [h.mate _ (by omega), show a-1-(a-1-j) = j by omega]⟩
end MMN.Flip
