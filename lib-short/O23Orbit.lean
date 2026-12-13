import O23Swap
namespace MMN.O23
open KneserFactor KneserW Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem card_iter (x : Finset (Fin n)) (hx : 2 * x.card < n) (t : ℕ) :
    (fac^[t] x).card = x.card := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', card_fac _ (by omega), ih]
theorem iter_lt {x : Finset (Fin n)} (hx : 2 * x.card < n) (t : ℕ) : 2 * (fac^[t] x).card < n := by
  rwa [card_iter x hx]
theorem iter_fac_inj {a b : Finset (Fin n)} (ha : 2 * a.card < n) (hb : 2 * b.card < n) (t : ℕ)
    (h : fac^[t] a = fac^[t] b) : a = b := by
  induction t generalizing a b with
  | zero => exact h
  | succ t ih => exact fac_inj ha hb (ih (by rwa [card_fac _ ha]) (by rwa [card_fac _ hb]) h)
theorem exists_fac_period (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ∃ T : ℕ, 0 < T ∧ fac^[T] x = x := by
  classical
  let f : {z : Finset (Fin n) // z.card = x.card} → {z : Finset (Fin n) // z.card = x.card} := fun z =>
    ⟨fac z.1, (card_fac _ (by rw [z.2]; exact hx)).trans z.2⟩
  have hi : Function.Injective f := fun z w h =>
    Subtype.ext (fac_inj (by rw [z.2]; exact hx) (by rw [w.2]; exact hx) (congrArg Subtype.val h))
  have hit : ∀ t, (f^[t] ⟨x, rfl⟩).1 = fac^[t] x := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  refine ⟨_, Function.minimalPeriod_pos_of_mem_periodicPts (hi.mem_periodicPts ⟨x, rfl⟩), ?_⟩
  rw [← hit, Function.iterate_minimalPeriod]
theorem adjacent_ten (x : Finset (Fin n)) (p : Fin n)
    (hp : p ∈ x) (hq : p + 1 ∉ x) : p + 1 ∈ fac x := by
  have hr : ret x p = 2 := ret_eq_of x p 2 (by omega)
    (by simp [wsum, Finset.sum_range_succ, sgn, hp, hq])
    fun t _ _ => by rw [show t = 1 by omega, wsum_one x p hp]; simp
  exact Finset.mem_image.mpr ⟨p, hp, by simp [mate, hr]⟩
theorem always_covered_successor (P : ℕ → Fin n → Prop) (T : ℕ) (hT : 0 < T)
    (hperiod : ∀ t p, P (t + T) p ↔ P t p)
    (hdis : ∀ t p, P t p → ¬ P (t + 1) p)
    (hten : ∀ t p, P t p → ¬ P t (p + 1) → P (t + 1) (p + 1))
    (p : Fin n) (hp : ∀ t, P t p ∨ P (t + 1) p) :
    ∀ t, P t (p + 1) ∨ P (t + 1) (p + 1) := by
  intro t
  by_contra! h
  have hall : ∀ m, P (t + 1 + 2 * m) p ∧ ¬ P (t + 1 + 2 * m) (p + 1) := by
    intro m
    induction m with
    | zero => exact ⟨(hp t).resolve_left fun ht => h.2 (hten t p ht h.1), h.2⟩
    | succ m ih =>
      rw [show t + 1 + 2 * (m + 1) = t + 1 + 2 * m + 1 + 1 by omega]
      exact ⟨(hp _).resolve_left (hdis _ p ih.1), hdis _ _ (hten _ p ih.1 ih.2)⟩
  have := hten _ p (hall (T - 1)).1 (hall (T - 1)).2
  rw [show t + 1 + 2 * (T - 1) + 1 = t + T + T by omega, hperiod, hperiod] at this
  exact h.1 this
theorem exists_unmatched_iterate (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (p : Fin n) : ∃ t, p ∉ fac^[t] x ∧ p ∉ fac (fac^[t] x) := by
  obtain ⟨T, hT, hcycle⟩ := exists_fac_period x hx
  by_contra! h
  have hall : ∀ (m t : ℕ), p + (m : Fin n) ∈ fac^[t] x ∨ p + (m : Fin n) ∈ fac^[t + 1] x := by
    intro m
    induction m with
    | zero => intro t; simpa [Function.iterate_succ_apply'] using (em _).imp_right (h t)
    | succ m ih =>
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        always_covered_successor (fun t q => q ∈ fac^[t] x) T hT
          (fun t q => by simp only [Function.iterate_add_apply, hcycle])
          (fun t q hq h => Finset.disjoint_left.mp (disjoint_fac _ (iter_lt hx t)) hq
            (by simpa only [Function.iterate_succ_apply'] using h))
          (fun t q hq hn => by
            simpa only [Function.iterate_succ_apply'] using (adjacent_ten _ q hq hn)) _ ih
  obtain ⟨q, hq, hqf⟩ := MMN.exists_unmatched x hx
  exact (by simpa using hall (q - p).val 0 : q ∈ x ∨ q ∈ fac x).elim hq hqf
theorem exists_free_after (x : Finset (Fin n)) (hx : 2 * x.card < n) (p : Fin n) (s : ℕ) :
    ∃ t, s ≤ t ∧ p ∉ fac^[t] x ∧ p ∉ fac (fac^[t] x) := by
  obtain ⟨t, ht, htf⟩ := exists_unmatched_iterate _ (iter_lt hx s) p
  exact ⟨t + s, by omega, by rwa [Function.iterate_add_apply], by rwa [Function.iterate_add_apply]⟩
end MMN.O23
