import N8Sibling

/-! N8 step, S2d (block level): a node cannot end with a mountain followed by a mountain. -/

namespace MMN.N8Step

open KneserW MMN.Glider

/-- Bulge case: after a bulge ending in a mountain, the parent cannot rise by only `a`. -/
theorem bulge_contra {hP : List Bool} (hD : IsDyck hP) (hne : hP ≠ [])
    (hpr : ∀ t, 0 < t → t < hP.length → 0 < hAt hP t)
    {k : ℕ} (hk : 1 ≤ k) (hkH : k + 1 ≤ maxH hP) {a : ℕ} (ha : 0 < a)
    (hA : 2*a ≤ lastUp hP (k+1))
    (hb1 : ∀ j < 2*a, hP.getD (lastUp hP (k+1) - 2*a + j) false = decide (j < a))
    (hb2 : ∀ j < 2*a, lastUp hP (k+1) + j < hP.length →
      hP.getD (lastUp hP (k+1) + j) false = decide (j < a)) : False := by
  have hs := lastUp_spec hP (by omega : 1 ≤ k+1) hkH
  set A' := lastUp hP (k+1) with hAdef
  have hpk := peak_spec hP
  have hstep := hAt_step hP A' (by omega) false
  rw [hs.2.1, if_pos rfl] at hstep
  have hA0 : hAt hP A' = k := by have := hs.2.2.1; push_cast at this; omega
  have hm : ∀ t, t ≤ 2*a → hAt (mountain a) t = ((min t a : ℕ) : ℤ) - ((min (t-a) a : ℕ) : ℤ) :=
    fun t _ => mountain_height a t
  -- the mountain before `A'`
  have hpre : ∀ t, t ≤ 2*a → hAt hP (A' - 2*a + t) = hAt hP (A' - 2*a) + hAt (mountain a) t :=
    fun t ht => hAt_add hP (mountain a) _ t (by omega) (by simp; omega)
      (fun j hj => by rw [hb1 j (by omega), mountain_getD])
  have hbase : hAt hP (A' - 2*a) = k := by
    have := hpre (2*a) le_rfl
    rw [show A' - 2*a + 2*a = A' by omega, hA0, hm _ le_rfl] at this
    simp at this; omega
  have hmid : hAt hP (A' - a) = k + a := by
    have := hpre a (by omega)
    rw [show A' - 2*a + a = A' - a by omega, hbase, hm _ (by omega)] at this
    simp at this; omega
  -- the mountain after `A'`
  have hpost : ∀ t, t ≤ 2*a → A' + t ≤ hP.length → hAt hP (A' + t) = k + hAt (mountain a) t :=
    fun t ht htl => by
      rw [hAt_add hP (mountain a) _ t htl (by simp; omega) (fun j hj => by
        rw [hb2 j (by omega) (by omega), mountain_getD]), hA0]
  have hfit : A' + 2*a ≤ hP.length := by
    by_contra hlt
    have := hpost (hP.length - A') (by omega) (by omega)
    rw [show A' + (hP.length - A') = hP.length by omega, hAt_length, hD.1, hm _ (by omega)] at this
    omega
  have hpeak : A' + 2*a < peak hP := by
    by_contra hle
    have h1 := lt_peak hP (show A' - a < peak hP by omega)
    have h2 := hpost (peak hP - A') (by omega) (by omega)
    rw [show A' + (peak hP - A') = peak hP by omega, hpk.2, hm _ (by omega)] at h2
    rw [hmid] at h1
    omega
  have hfl := lastUp_floor hP (by omega : 1 ≤ k+1) hkH (t := A' + 2*a) (by omega) (by omega)
  rw [hpost _ le_rfl hfit, hm _ le_rfl] at hfl
  simp at hfl; omega

/-- Dent and top-dent case: after a dent ending in a valley, the parent cannot climb back. -/
theorem down_contra {hP : List Bool} (hD : IsDyck hP)
    (hpr : ∀ t, 0 < t → t < hP.length → 0 < hAt hP t)
    {k : ℕ} (hk : 1 ≤ k) (hkH : k ≤ maxH hP) {a : ℕ} (ha : 0 < a)
    (hB : 2*a ≤ lastDown hP k)
    (hb1 : ∀ j < 2*a, hP.getD (lastDown hP k - 2*a + j) false = !decide (j < a))
    (hb2 : ∀ j < 2*a, lastDown hP k + j < hP.length →
      hP.getD (lastDown hP k + j) false = !decide (j < a)) : False := by
  have hs := lastDown_spec hP hD.1 hk hkH
  set B' := lastDown hP k with hBdef
  have hB0 : hAt hP B' = k := hs.2.2.2.1
  have hm : ∀ t, hAt (mountain a) t = ((min t a : ℕ) : ℤ) - ((min (t-a) a : ℕ) : ℤ) :=
    fun t => mountain_height a t
  have hpre : ∀ t, t ≤ 2*a → hAt hP (B' - 2*a + t) = hAt hP (B' - 2*a) - hAt (mountain a) t :=
    fun t ht => hAt_add_not hP (mountain a) _ t (by omega) (by simp; omega)
      (fun j hj => by rw [hb1 j (by omega), mountain_getD])
  have hbase : hAt hP (B' - 2*a) = k := by
    have := hpre (2*a) le_rfl
    rw [show B' - 2*a + 2*a = B' by omega, hB0, hm] at this
    simp at this; omega
  have hmid : hAt hP (B' - a) = k - a := by
    have := hpre a (by omega)
    rw [show B' - 2*a + a = B' - a by omega, hbase, hm] at this
    simp at this; omega
  have hka : (a : ℤ) < k := by
    have := hpr (B' - a) (by omega) (by omega)
    rw [hmid] at this; omega
  have hpost : ∀ t, t ≤ 2*a → B' + t ≤ hP.length → hAt hP (B' + t) = k - hAt (mountain a) t :=
    fun t ht htl => by
      rw [hAt_add_not hP (mountain a) _ t htl (by simp; omega) (fun j hj => by
        rw [hb2 j (by omega) (by omega), mountain_getD]), hB0]
  have hfit : B' + 2*a ≤ hP.length := by
    by_contra hlt
    have := hpost (hP.length - B') (by omega) (by omega)
    rw [show B' + (hP.length - B') = hP.length by omega, hAt_length, hD.1, hm] at this
    omega
  have hc := lastDown_ceiling hP hD.1 hk hkH (t := B' + 2*a) (by omega) hfit
  rw [hpost _ le_rfl hfit, hm] at hc
  simp at hc; omega

end MMN.N8Step
