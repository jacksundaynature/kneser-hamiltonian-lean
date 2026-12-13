import MMNLocalForward

/-! Any local track which remains at matched positions and only stays or advances
has unbounded forward motion. No winding equations or glider periodicity are used. -/
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- Exposure of each fixed position prevents a monotone matched-position track
from being bounded. -/
theorem counter_unbounded_of_matched (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (a : ℕ) (st : Fin n) (c : ℕ → ℕ) (hc : Monotone c)
    (hm : ∀ t, st + ((c t * a : ℕ) : Fin n) ∈ fac^[t] x ∨
      st + ((c t * a : ℕ) : Fin n) ∈ fac (fac^[t] x)) :
    ∀ r, ∃ t, r ≤ c t := by
  intro r
  induction r with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,hst,ht,htf⟩ := exists_unmatched_iterate_after x hx
      (st + ((c s * a : ℕ) : Fin n)) s
    have hle := hc hst
    have hne : c s ≠ c t := by
      intro he
      have h := hm t
      rw [← he] at h
      exact h.elim ht htf
    exact ⟨t, by omega⟩

noncomputable def localCounter (x : Finset (Fin n))
    (R : Finset (Fin n) → Fin n → Prop) (a : ℕ) (st : Fin n) : ℕ → ℕ := by
  classical
  exact fun t => Nat.rec 0 (fun t c =>
    if R (fac^[t+1] x) (st + ((c*a : ℕ) : Fin n)) then c else c+1) t

theorem localCounter_zero (x : Finset (Fin n)) (R : Finset (Fin n) → Fin n → Prop)
    (a : ℕ) (st : Fin n) : localCounter x R a st 0 = 0 := rfl

/-- The purely local sufficient condition: stay at the same matched start, or
advance by `a` and exhibit an open block. -/
theorem advancingTrack_of_local_rule (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (a : ℕ) (R : Finset (Fin n) → Fin n → Prop) (st : Fin n) (hstart : R x st)
    (hmatched : ∀ t q, R (fac^[t] x) q → q ∈ fac^[t] x ∨ q ∈ fac (fac^[t] x))
    (hstep : ∀ t q, R (fac^[t] x) q →
      R (fac^[t+1] x) q ∨
        (R (fac^[t+1] x) (q + (a : Fin n)) ∧
          OpenBlock a (q + (a : Fin n)) (fac^[t+1] x))) :
    AdvancingTrack x a := by
  classical
  let c := localCounter x R a st
  have hz : c 0 = 0 := rfl
  have hrec : ∀ t, c (t+1) =
      if R (fac^[t+1] x) (st + ((c t*a : ℕ) : Fin n)) then c t else c t+1 := by
    intro t
    rfl
  have hinc : ∀ t, c (t+1) = c t ∨ c (t+1) = c t+1 := by
    intro t
    rw [hrec]
    split_ifs <;> simp
  have hadd : ∀ m : ℕ, st + (((m+1)*a : ℕ) : Fin n) =
      (st + ((m*a : ℕ) : Fin n)) + (a : Fin n) := by
    intro m
    simp only [Nat.add_mul, one_mul, Nat.cast_add, add_assoc]
  have hstate : ∀ t, R (fac^[t] x) (st + ((c t*a : ℕ) : Fin n)) := by
    intro t
    induction t with
    | zero => simpa only [hz, zero_mul, Nat.cast_zero, add_zero, Function.iterate_zero_apply] using hstart
    | succ t ih =>
      rw [hrec]
      split_ifs with h
      · exact h
      · rw [hadd]
        exact ((hstep t _ ih).resolve_left h).1
  have hopen : ∀ t, c (t+1) = c t+1 →
      OpenBlock a (st + ((c (t+1)*a : ℕ) : Fin n)) (fac^[t+1] x) := by
    intro t ht
    have hn : ¬ R (fac^[t+1] x) (st + ((c t*a : ℕ) : Fin n)) := by
      intro h
      have he := hrec t
      rw [if_pos h] at he
      omega
    rw [ht, hadd]
    exact ((hstep t _ (hstate t)).resolve_left hn).2
  have hmono : Monotone c := monotone_nat_of_le_succ (fun t => by
    rcases hinc t with h | h <;> omega)
  exact ⟨st,c,hz,hinc,
    counter_unbounded_of_matched x hx a st c hmono (fun t => hmatched t _ (hstate t)),hopen⟩

#print axioms counter_unbounded_of_matched
#print axioms localCounter_zero
#print axioms advancingTrack_of_local_rule
end MMN.Flip
