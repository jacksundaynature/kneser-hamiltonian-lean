import MMNCut2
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
  | succ t ih => rw [Function.iterate_succ_apply', card_fac _ (by omega), ih]
theorem Q_iterate_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (s t : ℕ) :
    Q s (word (fac^[t] x)) = Q s (word x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Q_word_fac _ (by rw [card_iterate_fac x hx]; exact hx), ih]
theorem nu_iterate_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (t : ℕ) :
    nu (fac^[t] x) = nu x := by
  simp only [nu, Q_iterate_fac x hx]
theorem v1_iterate_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (t : ℕ) :
    v1 (fac^[t] x) = v1 x := by
  simp only [v1, Q_iterate_fac x hx, nu_iterate_fac x hx]
theorem v1_pos (x : Finset (Fin n)) : 0 < v1 x :=
  List.length_pos_iff.mpr (List.ne_nil_of_mem (a := 0) (by simp [nu, NeZero.pos n]))
def OpenBlock (a : ℕ) (st : Fin n) (z : Finset (Fin n)) : Prop :=
  (∀ j < a, st + (j : Fin n) ∈ z) ∧
  (∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ z) ∧
  st + ((2 * a : ℕ) : Fin n) ∉ z ∧ st + ((2 * a : ℕ) : Fin n) ∉ fac z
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
def AdvancingTrack (x : Finset (Fin n)) (a : ℕ) : Prop :=
  ∃ st : Fin n, ∃ c : ℕ → ℕ,
    c 0 = 0 ∧
    (∀ t, c (t + 1) = c t ∨ c (t + 1) = c t + 1) ∧
    (∀ r, ∃ t, r ≤ c t) ∧
    ∀ t, c (t + 1) = c t + 1 →
      OpenBlock a (st + ((c (t + 1) * a : ℕ) : Fin n)) (fac^[t + 1] x)
theorem flip_vertex_of_advancingTrack (x : Finset (Fin n))
    (htrack : AdvancingTrack x (v1 x)) (p : Fin n) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) := by
  obtain ⟨st, c, hzero, hstep, hu, ho⟩ := htrack
  obtain ⟨r, hr, j, hj, hp⟩ := positive_blocks_cover _ (v1_pos x) st p (if v1 x % 2 = 0 then v1 x else 0)
  obtain ⟨t, ht, hmin⟩ : ∃ t, r ≤ c t ∧ ∀ s < t, ¬ r ≤ c s :=
    ⟨_, Nat.find_spec (hu r), fun s => Nat.find_min _⟩
  cases t with
  | zero => omega
  | succ t =>
    have := hmin t (by omega)
    have := hstep t
    obtain ⟨h1, h2, h3, h4⟩ := ho t (by omega)
    rw [show c (t + 1) = r by omega] at h1 h2 h3 h4
    exact ⟨t + 1, _, h1, h2, h3, h4, j, hj, hp⟩
end MMN.Flip
