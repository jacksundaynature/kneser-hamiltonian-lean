import N8Sibling
namespace MMN.N8Step
open KneserW MMN.Glider
theorem root_mountain_shift (a e : ℕ) :
    (Gl.mk (ups (mountain a)) (dns (mountain a))).shift e =
      (Gl.mk (List.range a) ((List.range a).map (a+·))).shift e := by
  rw [(mountain_roots a).1, (mountain_roots a).2]
theorem child_contra {hP : List Bool} (hh : IsDyck hP) (hne : hP ≠ [])
    (hpr : ∀ t, 0 < t → t < hP.length → 0 < hAt hP t) {oE : ℕ × List Bool} (hE : oE ∈ children hP)
    {fl : Bool} (hok : ChildOK hP oE fl) {a : ℕ} (ha : 0 < a) (h2a : 2*a ≤ oE.2.length)
    (hb1 : ∀ j < 2*a, oE.2.getD (oE.2.length - 2*a + j) false = decide (j < a))
    (hb2 : ∀ j < 2*a, oE.1 + oE.2.length + j < hP.length →
      hP.getD (oE.1 + oE.2.length + j) false = xor fl (decide (j < a))) : False := by
  obtain ⟨hc, -, hend⟩ := hok
  have hw : ∀ j < 2*a, hP.getD (oE.1 + oE.2.length - 2*a + j) false = xor fl (decide (j < a)) := by
    intro j hj
    have := (hc (oE.2.length - 2*a + j) (by omega)).2
    rw [hb1 j hj, show oE.1 + (oE.2.length - 2*a + j) = oE.1 + oE.2.length - 2*a + j by omega] at this
    rw [this]; cases fl <;> simp
  have h2P : 2*a ≤ oE.1 + oE.2.length := by omega
  rcases child_cases hh (maxH_pos hh hne) hE with ⟨k, hk, hkH, rfl⟩ | ⟨k, s, hk, hkH, hps, hsB, rfl⟩
  · have hs := lastUp_spec hP (by omega : 1 ≤ k+1) hkH
    have := lastUp_order hP hk hkH
    have := (peak_spec hP).1
    generalize hPd : (lastUp hP k + 1, seg hP (lastUp hP k + 1) (lastUp hP (k+1))).1 +
      (lastUp hP k + 1, seg hP (lastUp hP k + 1) (lastUp hP (k+1))).2.length = P at hw hb2 hend h2P
    dsimp only at hPd
    rw [MMN.N8Copy.length_seg' _ (by omega)] at hPd
    obtain rfl : P = lastUp hP (k+1) := by omega
    rw [hs.2.1] at hend
    obtain rfl : fl = false := by cases fl <;> simp at hend ⊢
    simp only [Bool.false_xor] at hw hb2
    set A' := lastUp hP (k+1) with hAdef
    have hpk := peak_spec hP
    have hstep := hAt_step hP A' (by omega) false
    rw [hs.2.1, if_pos rfl] at hstep
    have hA0 : hAt hP A' = k := by have := hs.2.2.1; push_cast at this; omega
    have hpre : ∀ t, t ≤ 2*a → hAt hP (A' - 2*a + t) = hAt hP (A' - 2*a) + hAt (mountain a) t :=
      fun t ht => hAt_add hP (mountain a) _ t (by omega) (by simp; omega)
        (fun j hj => by rw [hw j (by omega), mountain_getD])
    have h1 := hpre (2*a) le_rfl
    have h2 := hpre a (by omega)
    rw [show A' - 2*a + 2*a = A' by omega, hA0, mountain_height] at h1
    rw [show A' - 2*a + a = A' - a by omega, mountain_height] at h2
    simp at h1 h2
    have hpost : ∀ t, t ≤ 2*a → A' + t ≤ hP.length → hAt hP (A' + t) = k + hAt (mountain a) t :=
      fun t ht htl => by
        rw [hAt_add hP (mountain a) _ t htl (by simp; omega) (fun j hj => by
          rw [hb2 j (by omega) (by omega), mountain_getD]), hA0]
    have hfit : A' + 2*a ≤ hP.length := by
      by_contra hlt
      have := hpost (hP.length - A') (by omega) (by omega)
      rw [show A' + (hP.length - A') = hP.length by omega, hAt_length, hh.1, mountain_height] at this
      omega
    have hpeak : A' + 2*a < peak hP := by
      by_contra hle
      have h3 := lt_peak hP (show A' - a < peak hP by omega)
      have h4 := hpost (peak hP - A') (by omega) (by omega)
      rw [show A' + (peak hP - A') = peak hP by omega, hpk.2, mountain_height] at h4
      omega
    have hfl := lastUp_floor hP (by omega : 1 ≤ k+1) hkH (t := A' + 2*a) (by omega) (by omega)
    rw [hpost _ le_rfl hfit, mountain_height] at hfl
    simp at hfl; omega
  · have hs := lastDown_spec hP hh.1 hk hkH
    generalize hPd : (s, (seg hP s (lastDown hP k)).map not).1 +
      (s, (seg hP s (lastDown hP k)).map not).2.length = P at hw hb2 hend h2P
    dsimp only at hPd
    rw [List.length_map, MMN.N8Copy.length_seg' _ hs.2.1.le] at hPd
    obtain rfl : P = lastDown hP k := by omega
    have h3 := hs.2.2.1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.2.1, Option.getD_some] at h3 hend
    rw [h3] at hend
    obtain rfl : fl = true := by cases fl <;> simp at hend ⊢
    simp only [Bool.true_xor] at hw hb2
    set B' := lastDown hP k with hBdef
    have hB0 : hAt hP B' = k := hs.2.2.2.1
    have hpre : ∀ t, t ≤ 2*a → hAt hP (B' - 2*a + t) = hAt hP (B' - 2*a) - hAt (mountain a) t :=
      fun t ht => hAt_add_not hP (mountain a) _ t (by omega) (by simp; omega)
        (fun j hj => by rw [hw j (by omega), mountain_getD])
    have h1 := hpre (2*a) le_rfl
    have h2 := hpre a (by omega)
    rw [show B' - 2*a + 2*a = B' by omega, hB0, mountain_height] at h1
    rw [show B' - 2*a + a = B' - a by omega, mountain_height] at h2
    simp at h1 h2
    have hka : (a : ℤ) < k := by have := hpr (B' - a) (by omega) (by omega); omega
    have hpost : ∀ t, t ≤ 2*a → B' + t ≤ hP.length → hAt hP (B' + t) = k - hAt (mountain a) t :=
      fun t ht htl => by
        rw [hAt_add_not hP (mountain a) _ t htl (by simp; omega) (fun j hj => by
          rw [hb2 j (by omega) (by omega), mountain_getD]), hB0]
    have hfit : B' + 2*a ≤ hP.length := by
      by_contra hlt
      have := hpost (hP.length - B') (by omega) (by omega)
      rw [show B' + (hP.length - B') = hP.length by omega, hAt_length, hh.1, mountain_height] at this
      omega
    have hc := lastDown_ceiling hP hh.1 hk hkH (t := B' + 2*a) (by omega) hfit
    rw [hpost _ le_rfl hfit, mountain_height] at hc
    simp at hc; omega
theorem sibling_list {D : List Bool} (hD : IsDyck D) {a : ℕ} (ha : 0 < a) {o : ℕ}
    {W : List Bool} {fl : Bool} (hn : IsNode D o W fl) (hfl : fl = false) {o' : ℕ}
    (ho : (o', mountain a) ∈ hills W)
    (hbits : ∀ j < 2*a, o + o' + 2*a + j < D.length ∧
      D.getD (o + o' + 2*a + j) false = decide (j < a)) :
    (Gl.mk (List.range a) ((List.range a).map (a+·))).shift (o + o' + 2*a) ∈ gamma D := by
  obtain ⟨hW, hlen, hbW⟩ := node_spec hD hn
  have hend := mountain_end ha ho
  have hγ : ∀ j < 2*a, o' + j < W.length ∧ W.getD (o' + j) false = decide (j < a) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hill_getD W ho j (by simp; omega)
    exact ⟨h1, by rw [← h2, mountain_getD]⟩
  by_cases hlt : o' + 2*a < W.length
  · obtain ⟨h', ho'⟩ := hills_next hW ho (by simpa using hlt)
    rw [mountain_length] at ho'
    have hm := hill_is_mountain hW ho' ha (fun j hj hjl => by
      obtain ⟨h3, h4⟩ := hill_getD W ho' j hjl
      rw [h4]
      have h5 := hbW _ h3
      rw [hfl, Bool.false_xor] at h5
      rw [← h5, show o + (o' + 2*a + j) = o + o' + 2*a + j by omega]
      exact (hbits j hj).2)
    subst hm
    have := node_glider hD hn ho'
    rwa [root_mountain_shift, show o + (o' + 2*a) = o + o' + 2*a by omega] at this
  · exfalso
    have hq : o' + 2*a = W.length := by omega
    cases hn with
    | root =>
      have := (hbits 0 (by omega)).1
      omega
    | @child oP WP flP oP' hP oE fl' hnP hoP hE hok =>
      obtain ⟨hWP, -, hbWP⟩ := node_spec hD hnP
      have hh := hills_spec hWP hoP
      refine child_contra hh.1 hh.2 (hills_primitive hWP hoP) hE hok ha (by omega)
        (fun j hj => by rw [show oE.2.length - 2*a + j = o' + j by omega]; exact (hγ j hj).2)
        fun j hj hl => ?_
      obtain ⟨h1, h2⟩ := hill_getD WP hoP _ hl
      have h3 := (hbits j hj).2
      rw [show oP + oP' + oE.1 + o' + 2*a + j = oP + (oP' + (oE.1 + oE.2.length + j)) by omega,
        hbWP _ h1] at h3
      rw [h2]
      generalize WP.getD _ false = w at h3 ⊢
      generalize decide (j < a) = d at h3 ⊢
      revert h3 hfl; cases flP <;> cases fl' <;> cases w <;> cases d <;> decide
end MMN.N8Step
