import MMNCut2

/-!
Supporting results for work order N8. The three definitions below are the
fixed definitions from the order. This module does not assume a glider theorem.
-/

namespace MMN.Flip

open KneserW KneserFactor Fin.CommRing

variable {n : ℕ} [NeZero n]

def nu (x : Finset (Fin n)) : ℕ := Q 0 (word x) - Q 1 (word x)

def v1 (x : Finset (Fin n)) : ℕ :=
  ((List.range n).filter fun s => decide (Q s (word x) - Q (s + 1) (word x) = nu x)).length

def chiPat (p : Fin n) (a : ℕ) (z : Finset (Fin n)) : Prop :=
  ∃ st : Fin n, (∀ j < a, st + (j : Fin n) ∈ z) ∧ (∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ z) ∧
    st + ((2 * a : ℕ) : Fin n) ∉ z ∧ st + ((2 * a : ℕ) : Fin n) ∉ fac z ∧
    ∃ j < a, p = st + (((if a % 2 = 0 then a else 0) + j : ℕ) : Fin n)

theorem card_iterate_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (t : ℕ) :
    (fac^[t] x).card = x.card := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', card_fac _ (by omega), ih]

theorem Q_iterate_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (s t : ℕ) :
    Q s (word (fac^[t] x)) = Q s (word x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Q_word_fac _ (by rw [card_iterate_fac x hx]; exact hx), ih]

theorem nu_iterate_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (t : ℕ) :
    nu (fac^[t] x) = nu x := by
  simp only [nu, Q_iterate_fac x hx]

theorem v1_iterate_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (t : ℕ) :
    v1 (fac^[t] x) = v1 x := by
  simp only [v1, Q_iterate_fac x hx, nu_iterate_fac x hx]

theorem v1_pos (x : Finset (Fin n)) : 0 < v1 x := by
  have hmem : 0 ∈ (List.range n).filter
      (fun s => decide (Q s (word x) - Q (s + 1) (word x) = nu x)) := by
    simp [nu, NeZero.pos n]
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)

theorem v1_le (x : Finset (Fin n)) : v1 x ≤ n := by
  exact (List.length_filter_le _ _).trans_eq List.length_range

/-- An open, non-inverted block, without selecting a distinguished position. -/
def OpenBlock (a : ℕ) (st : Fin n) (z : Finset (Fin n)) : Prop :=
  (∀ j < a, st + (j : Fin n) ∈ z) ∧
  (∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ z) ∧
  st + ((2 * a : ℕ) : Fin n) ∉ z ∧ st + ((2 * a : ℕ) : Fin n) ∉ fac z

theorem chiPat_iff (p : Fin n) (a : ℕ) (z : Finset (Fin n)) :
    chiPat p a z ↔ ∃ st, OpenBlock a st z ∧
      ∃ j < a, p = st + (((if a % 2 = 0 then a else 0) + j : ℕ) : Fin n) := by
  simp only [chiPat, OpenBlock, and_assoc]

/-- Consecutive blocks of length `a` at positive multiples of `a` cover the circle.
No coprimality hypothesis on `a` and `n` is needed. -/
theorem positive_blocks_cover (a : ℕ) (ha : 0 < a) (st p : Fin n) (offset : ℕ) :
    ∃ r > 0, ∃ j < a, p = st + ((r * a : ℕ) : Fin n) + ((offset + j : ℕ) : Fin n) := by
  let q : Fin n := p - st - (offset : Fin n)
  refine ⟨q.val / a + n, Nat.add_pos_right _ (NeZero.pos n), q.val % a,
    Nat.mod_lt _ ha, ?_⟩
  have hdiv := Nat.div_add_mod q.val a
  have heq : (q.val / a + n) * a + (offset + q.val % a) = q.val + n * a + offset := by
    nlinarith
  rw [add_assoc, ← Nat.cast_add, heq]
  simp only [Nat.cast_add, Nat.cast_mul, Fin.natCast_self, zero_mul, add_zero,
    Fin.cast_val_eq_self]
  dsimp [q]
  abel

/-- The spatial coverage part of flip-vertex, assuming open blocks at each move count. -/
theorem chiPat_of_open_multiples (x : Finset (Fin n)) (a : ℕ) (ha : 0 < a)
    (st : Fin n)
    (hopen : ∀ r : ℕ, 0 < r → ∃ t, OpenBlock a
      (st + ((r * a : ℕ) : Fin n)) (fac^[t] x)) (p : Fin n) :
    ∃ t, chiPat p a (fac^[t] x) := by
  obtain ⟨r, hr, j, hj, hp⟩ := positive_blocks_cover a ha st p
    (if a % 2 = 0 then a else 0)
  obtain ⟨t, ht⟩ := hopen r hr
  exact ⟨t, (chiPat_iff p a _).mpr ⟨_, ht, j, hj, hp⟩⟩

/-- A counter with increments zero or one reaches each positive value on an increment. -/
theorem counter_hits_on_increment (c : ℕ → ℕ) (hzero : c 0 = 0)
    (hstep : ∀ t, c (t + 1) = c t ∨ c (t + 1) = c t + 1)
    (hunbounded : ∀ r, ∃ t, r ≤ c t) (r : ℕ) (hr : 0 < r) :
    ∃ t, c (t + 1) = r ∧ c (t + 1) = c t + 1 := by
  let t := Nat.find (hunbounded r)
  have ht : r ≤ c t := Nat.find_spec (hunbounded r)
  have htpos : 0 < t := by
    by_contra h
    have : t = 0 := by omega
    rw [this, hzero] at ht
    omega
  have hprev : ¬r ≤ c (t - 1) := Nat.find_min (hunbounded r) (by omega)
  have hs := hstep (t - 1)
  have he : t - 1 + 1 = t := by omega
  rw [he] at hs
  refine ⟨t - 1, ?_, ?_⟩ <;> rw [he] <;> omega

/-- A sufficient tracking interface. Only advances must exhibit an open block;
stationary states may be inverted or trapped. -/
def AdvancingTrack (x : Finset (Fin n)) (a : ℕ) : Prop :=
  ∃ st : Fin n, ∃ c : ℕ → ℕ,
    c 0 = 0 ∧
    (∀ t, c (t + 1) = c t ∨ c (t + 1) = c t + 1) ∧
    (∀ r, ∃ t, r ≤ c t) ∧
    ∀ t, c (t + 1) = c t + 1 →
      OpenBlock a (st + ((c (t + 1) * a : ℕ) : Fin n)) (fac^[t + 1] x)

/-- Fully proved reduction of the fixed target to the tracking interface. -/
theorem flip_vertex_of_advancingTrack (x : Finset (Fin n))
    (htrack : AdvancingTrack x (v1 x)) (p : Fin n) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) := by
  obtain ⟨st, c, hzero, hstep, hu, ho⟩ := htrack
  apply chiPat_of_open_multiples x (v1 x) (v1_pos x) st ?_ p
  intro r hr
  obtain ⟨t, ht, hinc⟩ := counter_hits_on_increment c hzero hstep hu r hr
  refine ⟨t + 1, ?_⟩
  simpa only [ht] using ho t hinc

end MMN.Flip
