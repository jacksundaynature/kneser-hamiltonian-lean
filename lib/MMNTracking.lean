import MMNFlipBase
import MMNMotion

/-!
An explicit interface for the still-needed combinatorial dynamics. The
consequences of this interface are proved here, without assuming its existence.
-/

namespace MMN.Flip

open KneserFactor Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- Data over a common period of the configuration and labelled gliders.
`winding i` counts full turns of the i-th glider. `moves` counts advances of
the selected slowest glider; an advance shifts it by `a` positions. -/
structure PeriodicMotionData (x : Finset (Fin n)) (a : ℕ) where
  others : ℕ
  speeds : Fin (others + 1) → ℕ
  winding : Fin (others + 1) → ℕ
  sorted : Monotone speeds
  first_speed : speeds 0 = a
  mass : ∑ i, speeds i = x.card
  period : ℕ
  period_pos : 0 < period
  equations : ∀ i, (n : ℝ) * (winding i : ℝ) = (speeds i : ℝ) * (period : ℝ) +
    ∑ j, 2 * min (speeds i : ℝ) (speeds j : ℝ) * ((winding i : ℝ) - (winding j : ℝ))
  start : Fin n
  moves : ℕ → ℕ
  zero : moves 0 = 0
  step : ∀ t, moves (t + 1) = moves t ∨ moves (t + 1) = moves t + 1
  lap : ∀ t, moves (t + period) = moves t + moves period
  displacement : a * moves period = n * winding 0
  open_after_move : ∀ t, moves (t + 1) = moves t + 1 →
    OpenBlock a (start + ((moves (t + 1) * a : ℕ) : Fin n)) (fac^[t + 1] x)

/-- Positive drift plus a repeated increment makes a natural counter unbounded. -/
theorem counter_unbounded_of_lap (c : ℕ → ℕ) (P : ℕ) (hzero : c 0 = 0)
    (hpos : 0 < c P) (hlap : ∀ t, c (t + P) = c t + c P) :
    ∀ r, ∃ t, r ≤ c t := by
  have hmul : ∀ r, c (r * P) = r * c P := by
    intro r
    induction r with
    | zero => simpa using hzero
    | succ r ih => rw [Nat.succ_mul, hlap, ih, Nat.succ_mul]
  intro r
  refine ⟨r * P, ?_⟩
  rw [hmul]
  exact Nat.le_mul_of_pos_right r hpos

/-- The equations and the counting interpretation imply the precise track
interface required by the proved spatial coverage argument. -/
theorem PeriodicMotionData.advancing {x : Finset (Fin n)} {a : ℕ}
    (D : PeriodicMotionData x a) (hx : 2 * x.card < n) (ha : 0 < a) :
    AdvancingTrack x a := by
  have hfirst : (0 : ℝ) < (D.speeds 0 : ℝ) := by
    exact_mod_cast (D.first_speed ▸ ha)
  have hroom : (2 : ℝ) * ∑ j, (D.speeds j : ℝ) < (n : ℝ) := by
    have hn : 2 * (∑ j, D.speeds j) < n := by rw [D.mass]; exact hx
    exact_mod_cast hn
  have hwreal := Motion.slow_winding_pos
    (fun i => (D.speeds i : ℝ)) (fun i => (D.winding i : ℝ)) (n : ℝ) (D.period : ℝ)
    (fun i j hij => Nat.cast_le.mpr (D.sorted hij)) hfirst hroom
    (by exact_mod_cast D.period_pos) (Nat.cast_nonneg _) D.equations
  have hw : 0 < D.winding 0 := by exact_mod_cast hwreal
  have hm : 0 < D.moves D.period := by
    have hd := D.displacement
    have hn := NeZero.pos n
    by_contra h
    have hz : D.moves D.period = 0 := by omega
    rw [hz, mul_zero] at hd
    have := Nat.mul_pos hn hw
    omega
  exact ⟨D.start, D.moves, D.zero, D.step,
    counter_unbounded_of_lap D.moves D.period D.zero hm D.lap, D.open_after_move⟩

/-- Conditional T8, with all analytic and coverage steps discharged. -/
theorem flip_vertex_of_periodicMotionData (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (D : PeriodicMotionData x (v1 x)) (p : Fin n) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) :=
  flip_vertex_of_advancingTrack x (D.advancing hx (v1_pos x)) p

end MMN.Flip
