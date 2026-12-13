import N8Forward
import N8Run2
import N8BaseMountain

/-! N8 step, S3: a non-inverted minimum glider whose peak boundary has height 0 in `fac x`
moves forward by its speed. -/

namespace MMN.N8Step

open KneserW KneserFactor MMN.Glider Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem pos_succ (st : Fin n) (k : ℕ) :
    st + ((k : ℕ) : Fin n) + 1 = st + ((k + 1 : ℕ) : Fin n) := by
  push_cast; ring

theorem pos_sub (st : Fin n) (k i : ℕ) (h : i ≤ k) :
    st + ((k : ℕ) : Fin n) - ((i : ℕ) : Fin n) = st + ((k - i : ℕ) : Fin n) := by
  rw [show k = (k - i) + i by omega, Nat.cast_add, Nat.add_sub_cancel]; ring

/-- No matched zero of `x` in the window after a moving minimum glider. -/
theorem moving_window {x : Finset (Fin n)} (hx : 2 * x.card < n) (hpos : 0 < x.card)
    {st : Fin n} (hs : SlowBlock x (v1 x) st) (hn : st ∈ x) :
    ∀ j < v1 x, st + ((2 * v1 x + j : ℕ) : Fin n) ∉ fac x := by
  have ha := hs.speed_pos hx
  set a := v1 x with hadef
  have hb := hs.bits hx ha
  have hz0 : ∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ x := by
    rcases hb with ⟨-, -, h0⟩ | ⟨h, -⟩
    · exact h0
    · exact absurd hn h
  intro j hj
  induction j with
  | zero =>
    rcases after_glider hx hs hn with h | ⟨-, h⟩
    · exact fun hf => Finset.disjoint_left.mp (disjoint_fac x hx) h hf
    · simpa using h
  | succ j ih =>
    intro hf
    have hq := ih (by omega)
    have hnx : st + ((2 * a + (j + 1) : ℕ) : Fin n) ∉ x := fun h =>
      Finset.disjoint_left.mp (disjoint_fac x hx) h hf
    have e1 := pos_succ st (2 * a + j)
    rw [show 2 * a + j + 1 = 2 * a + (j + 1) by omega] at e1
    by_cases hqx : st + ((2 * a + j : ℕ) : Fin n) ∈ x
    · have := (peak_run x hx hpos _ hqx (by rw [e1]; exact hnx) (j + 1) (by omega)).1
      rw [pos_sub st _ _ (by omega), show 2 * a + j - (j + 1) = a + (a - 1) by omega] at this
      exact hz0 (a - 1) (by omega) this
    · have := unmatched_succ hx hqx hq (by rw [e1]; exact hnx)
      rw [e1] at this
      exact this hf

theorem minimum_moving' (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st) (hn : st ∈ x)
    (h0 : hY (fac x) (st + (v1 x : Fin n)) = 0) :
    SlowBlock (fac x) (v1 x) (st + (v1 x : Fin n)) ∧
      (¬ SlowBlock x (v1 x) (st + ((2 * v1 x : ℕ) : Fin n)) →
        OpenBlock (v1 x) (st + (v1 x : Fin n)) (fac x)) := by
  have ha := hs.speed_pos hx
  have hw := moving_window hx hpos hs hn
  set a := v1 x with hadef
  have hy : 2 * (fac x).card < n := by rw [card_fac x hx]; exact hx
  have hz0 : ∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ x := by
    rcases hs.bits hx ha with ⟨-, -, h0⟩ | ⟨h, -⟩
    · exact h0
    · exact absurd hn h
  have hy1 : ∀ j < a, st + (a : Fin n) + (j : Fin n) ∈ fac x := by
    intro j hj
    have := hs.matched' hx (a + j) (by omega)
    rw [show st + (a : Fin n) + (j : Fin n) = st + ((a + j : ℕ) : Fin n) by push_cast; ring]
    exact this.resolve_left (hz0 j hj)
  have hy0 : ∀ j < a, st + (a : Fin n) + ((a + j : ℕ) : Fin n) ∉ fac x := by
    intro j hj
    rw [show st + (a : Fin n) + ((a + j : ℕ) : Fin n) = st + ((2 * a + j : ℕ) : Fin n) by
      push_cast; ring]
    exact hw j hj
  refine ⟨baseMountain_slowBlock (fac x) hy a ha _ h0 hy1 hy0, fun hns => ?_⟩
  have h3 : st + (a : Fin n) + ((2 * a : ℕ) : Fin n) ∉ fac x := by
    -- `st + 3a` is not a matched zero of `x`
    rw [show st + (a : Fin n) + ((2 * a : ℕ) : Fin n) = st + ((2 * a + a : ℕ) : Fin n) by
      push_cast; ring]
    intro hf
    have hq := hw (a - 1) (by omega)
    have e1 := pos_succ st (2 * a + (a - 1))
    rw [show 2 * a + (a - 1) + 1 = 2 * a + a by omega] at e1
    have hnx : st + ((2 * a + a : ℕ) : Fin n) ∉ x := fun h =>
      Finset.disjoint_left.mp (disjoint_fac x hx) h hf
    by_cases hqx : st + ((2 * a + (a - 1) : ℕ) : Fin n) ∈ x
    · apply hns
      have hr := peak_run x hx hpos _ hqx (by rw [e1]; exact hnx)
      apply sibling_slow hx hs hn
      · intro j hj
        have := (hr (a - 1 - j) (by omega)).1
        rwa [pos_sub st _ _ (by omega), show 2 * a + (a - 1) - (a - 1 - j) = 2 * a + j by
          omega] at this
      · intro j hj
        have := (hr j hj).2
        rwa [show st + ((2 * a + (a - 1) : ℕ) : Fin n) + ((1 + j : ℕ) : Fin n) =
          st + ((3 * a + j : ℕ) : Fin n) by
            rw [add_assoc, ← Nat.cast_add, show 2 * a + (a - 1) + (1 + j) = 3 * a + j by
              omega]] at this
    · have := unmatched_succ hx hqx hq (by rw [e1]; exact hnx)
      rw [e1] at this
      exact this hf
  refine ⟨hy1, hy0, h3, ?_⟩
  · -- and it has height 0 in `fac x`, so it is not matched there
    intro hf
    have hH := (hY_mountain (fac x) hy a _ h0 hy1 hy0).2 a le_rfl
    rw [Nat.sub_self, show a + a = 2 * a by omega] at hH
    have := (mem_fac_iff_hY_pos (fac x) hy _ h3).mp hf
    omega

end MMN.N8Step
