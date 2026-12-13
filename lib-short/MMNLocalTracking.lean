import MMNLocalForward
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
noncomputable def localCounter (x : Finset (Fin n))
    (R : Finset (Fin n) → Fin n → Prop) (a : ℕ) (st : Fin n) : ℕ → ℕ := by
  classical
  exact fun t => Nat.rec 0 (fun t c =>
    if R (fac^[t+1] x) (st + ((c*a : ℕ) : Fin n)) then c else c+1) t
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
  have hrec : ∀ t, c (t+1) = if R (fac^[t+1] x) (st + ((c t*a : ℕ) : Fin n)) then c t else c t+1 := fun _ => rfl
  have hadd : ∀ m : ℕ, st + (((m+1)*a : ℕ) : Fin n) = (st + ((m*a : ℕ) : Fin n)) + (a : Fin n) := by simp [Nat.add_mul, add_assoc]
  have hstate : ∀ t, R (fac^[t] x) (st + ((c t*a : ℕ) : Fin n)) := by
    intro t
    induction t with
    | zero => simpa [show c 0 = 0 from rfl] using hstart
    | succ t ih =>
      rw [hrec]
      split_ifs with h
      · exact h
      · rw [hadd]
        exact ((hstep t _ ih).resolve_left h).1
  have hinc : ∀ t, c (t+1) = c t ∨ c (t+1) = c t+1 := fun t => by rw [hrec]; split_ifs <;> simp
  refine ⟨st, c, rfl, hinc, fun r => ?_, fun t ht => ?_⟩
  · induction r with
    | zero => simp
    | succ r ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨t,hst,ht,htf⟩ := exists_unmatched_iterate_after x hx (st + ((c s * a : ℕ) : Fin n)) s
      have := monotone_nat_of_le_succ (f := c) (fun m => by rcases hinc m with h | h <;> omega) hst
      have := hmatched t _ (hstate t)
      grind
  rw [hrec] at ht ⊢
  split_ifs at ht ⊢ with h
  · omega
  · rw [hadd]
    exact ((hstep t _ (hstate t)).resolve_left h).2
end MMN.Flip
