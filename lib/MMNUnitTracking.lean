import MMNUnitSpeed
import MMNShift
import MMNTracking

/-! Unconditional construction of the previously missing data in the unit-speed
sector. In particular, this proves the fixed flip-vertex statement for k = 2. -/

namespace MMN.Flip

open KneserW KneserFactor Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem periodic_motion_data_exists_of_Q_one_zero (x : Finset (Fin n))
    (hx : 0 < x.card) (hn : 2 * x.card < n) (hq : Q 1 (word x) = 0) :
    Nonempty (PeriodicMotionData x (v1 x)) := by
  have hs : Isolated x := isolated_of_Q_one_zero x (by omega) hq
  obtain ⟨i, hi, hg⟩ := isolated_has_gap hs hx hn
  have hcard : x.card - 1 + 1 = x.card := by omega
  have ha := v1_eq_one_of_Q_one_zero x hx hq
  rw [ha]
  refine ⟨{
    others := x.card - 1
    speeds := fun _ => 1
    winding := fun _ => 1
    sorted := fun _ _ _ => le_rfl
    first_speed := rfl
    mass := by simp [hcard]
    period := n
    period_pos := NeZero.pos n
    equations := by intro j; simp
    start := i
    moves := id
    zero := rfl
    step := fun t => Or.inr rfl
    lap := fun t => rfl
    displacement := by simp
    open_after_move := ?_
  }⟩
  intro t ht
  simpa only [id_eq, mul_one, iterate_fac_of_isolated hs] using
    openBlock_one_translate hs hi hg ((t + 1 : ℕ) : Fin n)

theorem flip_vertex_of_Q_one_zero (x : Finset (Fin n))
    (hx : 0 < x.card) (hn : 2 * x.card < n) (hq : Q 1 (word x) = 0) (p : Fin n) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) := by
  obtain ⟨D⟩ := periodic_motion_data_exists_of_Q_one_zero x hx hn hq
  exact flip_vertex_of_periodicMotionData x hn D p

/-- In this sector one turn of the underlying circle already suffices. -/
theorem flip_vertex_lt_n_of_Q_one_zero (x : Finset (Fin n))
    (hx : 0 < x.card) (hn : 2 * x.card < n) (hq : Q 1 (word x) = 0) (p : Fin n) :
    ∃ t < n, chiPat p (v1 x) (fac^[t] x) := by
  have hs : Isolated x := isolated_of_Q_one_zero x (by omega) hq
  obtain ⟨i, hi, hg⟩ := isolated_has_gap hs hx hn
  let t := (p - i).val
  have ht : (t : Fin n) = p - i := by simp [t]
  have ho := openBlock_one_translate hs hi hg (t : Fin n)
  have hst : i + (t : Fin n) = p := by rw [ht]; abel
  refine ⟨t, (p - i).isLt, ?_⟩
  rw [v1_eq_one_of_Q_one_zero x hx hq, iterate_fac_of_isolated hs]
  apply (chiPat_iff p 1 _).mpr
  refine ⟨i + (t : Fin n), ho, 0, by omega, ?_⟩
  simpa using hst.symm

theorem Q_one_zero_of_two_gliders_two_ones (x : Finset (Fin n))
    (hx : x.card = 2) (h2 : 2 ≤ nu x) : Q 1 (word x) = 0 := by
  simp only [nu, Q_zero_word, hx] at h2
  omega

/-- The exact T8 conclusion for every configuration of cardinality two. -/
theorem flip_vertex_card_two (hn : 7 ≤ n) (x : Finset (Fin n))
    (hx : x.card = 2) (p : Fin n) (h2 : 2 ≤ nu x) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) := by
  exact flip_vertex_of_Q_one_zero x (by omega) (by omega)
    (Q_one_zero_of_two_gliders_two_ones x hx h2) p

/-- The k = 1 target is vacuous: the number of gliders is at most the mass. -/
theorem nu_le_card (x : Finset (Fin n)) : nu x ≤ x.card := by
  simp only [nu, Q_zero_word]
  exact Nat.sub_le _ _

/-- T8 with the original hypotheses, for all k at most two. -/
theorem flip_vertex_small_card {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n)
    (x : Finset (Fin n)) (hx : x.card = k) (p : Fin n) (h2 : 2 ≤ nu x)
    (hk2 : k ≤ 2) : ∃ t, chiPat p (v1 x) (fac^[t] x) := by
  have hbound := nu_le_card x
  have he : k = 2 := by omega
  exact flip_vertex_card_two (by omega) x (by omega) p h2

end MMN.Flip
