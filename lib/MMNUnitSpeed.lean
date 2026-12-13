import MMNFlipBase

/-! Direct dynamics for configurations whose first cyclic deletion has no ones.
This module does not import the pending general dynamics obligation. -/

namespace MMN.Flip

open KneserW KneserFactor Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem Q_zero_word (x : Finset (Fin n)) : Q 0 (word x) = x.card := by
  classical
  simp only [Q, Function.iterate_zero, id_eq, word]
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
  simpa [Function.comp_def] using
    ((List.nodup_finRange n).card_eq_countP (P := fun i => i ∈ x)).symm

theorem r10_fixed_of_no_ones (l : List Bool) (h : true ∉ l) : r10 l = l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases b
    · simpa using congrArg (false :: ·) (ih (by simpa using h))
    · simp at h

theorem rc_fixed_of_no_ones (l : List Bool) (h : true ∉ l) : rc l = l := by
  rw [rc_of_not l, r10_fixed_of_no_ones l h]
  intro he
  exact h (List.mem_of_getLast? he)

theorem Q_succ_zero_of_Q_one_zero (x : Finset (Fin n))
    (h : Q 1 (word x) = 0) (s : ℕ) : Q (s + 1) (word x) = 0 := by
  have hzero : (rc (word x)).count true = 0 := h
  have hf := rc_fixed_of_no_ones (rc (word x)) (List.count_eq_zero.mp hzero)
  have hi : rc^[s] (rc (word x)) = rc (word x) := by
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply', ih, hf]
  simpa only [Q, Function.iterate_succ_apply, hi] using hzero

theorem v1_eq_one_of_Q_one_zero (x : Finset (Fin n)) (hx : 0 < x.card)
    (h : Q 1 (word x) = 0) : v1 x = 1 := by
  have hn : nu x = x.card := by simp [nu, Q_zero_word, h]
  have he : ∀ s, (Q s (word x) - Q (s + 1) (word x) = nu x) ↔ s = 0 := by
    intro s
    cases s with
    | zero => simp [nu]
    | succ s => simp [Q_succ_zero_of_Q_one_zero x h, hn, (Nat.ne_of_gt hx).symm]
  simp only [v1, he]
  rw [List.filter_eq]
  simp [List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr (NeZero.pos n))]

theorem isolated_of_Q_one_zero (x : Finset (Fin n)) (hn : 2 ≤ n)
    (h : Q 1 (word x) = 0) : ∀ i ∈ x, i + 1 ∉ x := by
  intro i hi hnext
  let w := (word x).rotate i.val
  have hlen : 2 ≤ w.length := by simpa [w, word] using hn
  have hfirst : w[0]? = some true := by
    simp [w, word_rotate, List.getElem?_ofFn, NeZero.pos n, hi]
  have hsecond : w[1]? = some true := by
    have he : (⟨1, show 1 < n by omega⟩ : Fin n) = 1 := by
      apply Fin.ext
      simp [Fin.val_one, Nat.mod_eq_of_lt (show 1 < n by omega)]
    simpa [w, word_rotate, List.getElem?_ofFn, show 1 < n by omega, he] using hnext
  have hrot : Q 1 w = 0 := by
    rw [← Q_isRotated 1 (⟨i.val, rfl⟩ : word x ~r w)]
    exact h
  obtain ⟨u, hu⟩ : ∃ u, w = true :: true :: u := by
    cases hw : w with
    | nil => simp [hw] at hlen
    | cons b l =>
      cases hl : l with
      | nil => simp [hw, hl] at hlen
      | cons c l =>
        simp only [hw, hl, List.getElem?_cons_zero, Option.some.injEq] at hfirst
        simp only [hw, hl, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hsecond
        exact ⟨l, by rw [hfirst, hsecond]⟩
  rw [hu] at hrot
  change (rc (true :: true :: u)).count true = 0 at hrot
  rw [rc_of_head _ (by simp), r10_tt] at hrot
  simp at hrot

end MMN.Flip
