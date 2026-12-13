import O23Swap

/-! # O2/O3: orbit facts without glider input

Copied (namespace changed) from the Codex N8 work, `MMNOrbit.lean` and `MMNLocalForward.lean`:
every position is an unmatched zero at some time of every orbit. Plus small invariances. -/

namespace MMN.O23

open KneserFactor KneserW Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem card_iter (x : Finset (Fin n)) (hx : 2 * x.card < n) (t : ℕ) :
    (fac^[t] x).card = x.card := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', card_fac _ (by omega), ih]

/-- The factor map is injective along iterates. -/
theorem iter_fac_inj {a b : Finset (Fin n)} (ha : 2 * a.card < n) (hb : 2 * b.card < n) (t : ℕ)
    (h : fac^[t] a = fac^[t] b) : a = b := by
  induction t generalizing a b with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact fac_inj ha hb (ih (by rw [card_fac _ ha]; exact ha) (by rw [card_fac _ hb]; exact hb) h)

theorem exists_fac_period (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ∃ T : ℕ, 0 < T ∧ fac^[T] x = x := by
  classical
  let S := {z : Finset (Fin n) // z.card = x.card}
  let f : S → S := fun z => ⟨fac z.val,
    (card_fac _ (by rw [z.property]; exact hx)).trans z.property⟩
  let y : S := ⟨x, rfl⟩
  have hi : Function.Injective f := by
    intro z w h
    apply Subtype.ext
    exact fac_inj (by rw [z.property]; exact hx) (by rw [w.property]; exact hx)
      (congrArg Subtype.val h)
  have hit : ∀ t, (f^[t] y).val = fac^[t] x := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [Function.iterate_succ_apply']
      change fac ((f^[t] y).val) = fac (fac^[t] x)
      rw [ih]
  have hp := hi.mem_periodicPts y
  refine ⟨Function.minimalPeriod f y, Function.minimalPeriod_pos_of_mem_periodicPts hp, ?_⟩
  have he := congrArg Subtype.val (Function.iterate_minimalPeriod (f := f) (x := y))
  simpa only [hit] using he

/-- An adjacent `10` is a matched pair. -/
theorem adjacent_ten (x : Finset (Fin n)) (p : Fin n)
    (hp : p ∈ x) (hq : p + 1 ∉ x) : p + 1 ∈ fac x := by
  have hr : ret x p = 2 := by
    apply ret_eq_of x p 2 (by omega)
    · rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, wsum_succ, wsum_succ, wsum_zero]
      simp [sgn, hp, hq]
    · intro t ht ht2
      have : t = 1 := by omega
      subst t
      simp [wsum_one x p hp]
  exact Finset.mem_image.mpr ⟨p, hp, by simp [mate, hr]⟩

theorem always_covered_successor (P : ℕ → Fin n → Prop) (T : ℕ) (hT : 0 < T)
    (hperiod : ∀ t p, P (t + T) p ↔ P t p)
    (hdis : ∀ t p, P t p → ¬ P (t + 1) p)
    (hten : ∀ t p, P t p → ¬ P t (p + 1) → P (t + 1) (p + 1))
    (p : Fin n) (hp : ∀ t, P t p ∨ P (t + 1) p) :
    ∀ t, P t (p + 1) ∨ P (t + 1) (p + 1) := by
  intro t
  by_contra h
  push_neg at h
  have hp0 : ¬ P t p := fun ht => h.2 (hten t p ht h.1)
  have hp1 : P (t + 1) p := (hp t).resolve_left hp0
  have pair_step : ∀ s, P s p → ¬ P s (p + 1) →
      P (s + 2) p ∧ ¬ P (s + 2) (p + 1) := by
    intro s hs hq
    have hn := hdis s p hs
    have hnext := (hp (s + 1)).resolve_left hn
    have hqn := hten s p hs hq
    exact ⟨by simpa [Nat.add_assoc] using hnext,
      by simpa [Nat.add_assoc] using hdis (s + 1) (p + 1) hqn⟩
  have hall : ∀ m, P (t + 1 + 2 * m) p ∧ ¬ P (t + 1 + 2 * m) (p + 1) := by
    intro m
    induction m with
    | zero => simpa using And.intro hp1 h.2
    | succ m ih =>
      have he : t + 1 + 2 * (m + 1) = (t + 1 + 2 * m) + 2 := by omega
      rw [he]
      exact pair_step _ ih.1 ih.2
  have hm := hall (T - 1)
  have hlast := hten (t + 1 + 2 * (T - 1)) p hm.1 hm.2
  have he : t + 1 + 2 * (T - 1) + 1 = (t + T) + T := by omega
  rw [he] at hlast
  exact h.1 ((hperiod t (p + 1)).mp ((hperiod (t + T) (p + 1)).mp hlast))

/-- Every position is an unmatched zero at some time on every orbit (Codex). -/
theorem exists_unmatched_iterate (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (p : Fin n) : ∃ t, p ∉ fac^[t] x ∧ p ∉ fac (fac^[t] x) := by
  classical
  obtain ⟨T, hT, hcycle⟩ := exists_fac_period x hx
  let P : ℕ → Fin n → Prop := fun t q => q ∈ fac^[t] x
  have hper : ∀ t q, P (t + T) q ↔ P t q := by
    intro t q
    dsimp [P]
    rw [Function.iterate_add_apply, hcycle]
  have hdis : ∀ t q, P t q → ¬ P (t + 1) q := by
    intro t q hq
    have hc : 2 * (fac^[t] x).card < n := by rw [card_iter x hx]; exact hx
    exact fun h => Finset.disjoint_left.mp (disjoint_fac _ hc) hq
      (by simpa only [P, Function.iterate_succ_apply'] using h)
  have hten : ∀ t q, P t q → ¬ P t (q + 1) → P (t + 1) (q + 1) := by
    intro t q hq hn
    simpa only [P, Function.iterate_succ_apply'] using adjacent_ten (fac^[t] x) q hq hn
  by_contra h
  have hp : ∀ t, P t p ∨ P (t + 1) p := by
    intro t
    by_cases ht : P t p
    · exact Or.inl ht
    · right
      by_contra ht1
      exact h ⟨t, ht, by simpa only [P, Function.iterate_succ_apply'] using ht1⟩
  have hall : ∀ (m t : ℕ), P t (p + (m : Fin n)) ∨ P (t + 1) (p + (m : Fin n)) := by
    intro m
    induction m with
    | zero => simpa using hp
    | succ m ih =>
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        always_covered_successor P T hT hper hdis hten (p + (m : Fin n)) ih
  obtain ⟨q, hq, hqf⟩ := MMN.exists_unmatched x hx
  have hf := hall (q - p).val 0
  have he : p + ((q - p).val : Fin n) = q := by simp
  rw [he] at hf
  exact hf.elim hq (by simpa [P] using hqf)

/-- Every position is free at some time after `s`. -/
theorem exists_free_after (x : Finset (Fin n)) (hx : 2 * x.card < n) (p : Fin n) (s : ℕ) :
    ∃ t, s ≤ t ∧ p ∉ fac^[t] x ∧ p ∉ fac (fac^[t] x) := by
  have hc : 2 * (fac^[s] x).card < n := by rw [card_iter x hx]; exact hx
  obtain ⟨t, ht, htf⟩ := exists_unmatched_iterate (fac^[s] x) hc p
  exact ⟨t + s, by omega, by simpa only [Function.iterate_add_apply] using ht,
    by simpa only [Function.iterate_add_apply] using htf⟩

end MMN.O23
