import N8Sibling2

/-! N8 step, S2d (block level): the sibling mountain is a glider. -/

namespace MMN.N8Step

open KneserW MMN.Glider

theorem root_mountain_shift (a e : ℕ) :
    (Gl.mk (ups (mountain a)) (dns (mountain a))).shift e =
      (Gl.mk (List.range a) ((List.range a).map (a+·))).shift e := by
  rw [(mountain_roots a).1, (mountain_roots a).2]

theorem sibling_list {D : List Bool} (hD : IsDyck D) {a : ℕ} (ha : 0 < a) {o : ℕ}
    {W : List Bool} {fl : Bool} (hn : IsNode D o W fl) (hfl : fl = false) {o' : ℕ}
    (ho : (o', mountain a) ∈ hills W)
    (hbits : ∀ j < 2*a, o + o' + 2*a + j < D.length ∧
      D.getD (o + o' + 2*a + j) false = decide (j < a)) :
    (Gl.mk (List.range a) ((List.range a).map (a+·))).shift (o + o' + 2*a) ∈ gamma D := by
  obtain ⟨hW, hlen, hbW⟩ := node_spec hD hn
  have hmne : mountain a ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hend := hills_end ho hmne
  rw [mountain_length] at hend
  -- the letters of the mountain inside `W`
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
      obtain ⟨hWP, hlenP, hbWP⟩ := node_spec hD hnP
      have hh := hills_spec hWP hoP
      have hprP := hills_primitive hWP hoP
      have hH := maxH_pos hh.1 hh.2
      have hPbit : ∀ u < hP.length, D.getD (oP + oP' + u) false = xor flP (hP.getD u false) := by
        intro u hu
        obtain ⟨h1, h2⟩ := hill_getD WP hoP u hu
        rw [h2, show oP + oP' + u = oP + (oP' + u) by omega, hbWP _ h1]
      -- the child bits in `D`
      have hcb : ∀ j < oE.2.length, D.getD (oP + oP' + oE.1 + j) false =
          xor (xor flP fl') (oE.2.getD j false) := hbW
      have hend2 := hok.2.1
      -- letters after the child, read in `hP`
      have hafter : ∀ j < 2*a, oE.1 + oE.2.length + j < hP.length →
          hP.getD (oE.1 + oE.2.length + j) false = xor flP (decide (j < a)) := by
        intro j hj hl
        have h1 := hPbit _ hl
        have h2 := (hbits j hj).2
        rw [show oP + oP' + oE.1 + o' + 2*a + j = oP + oP' + (oE.1 + oE.2.length + j) by
          omega, h1] at h2
        rw [← h2]; cases flP <;> simp
      simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at hE
      rcases hE with (⟨⟨a1, b1⟩, hab, rfl⟩ | ⟨⟨a1, b1⟩, hab, rfl⟩) | rfl
      · -- bulge
        obtain ⟨k, hk, hkH, rfl, rfl⟩ := up_pair hab
        have hs := lastUp_spec hP hk (by omega : k ≤ maxH hP)
        have hs' := lastUp_spec hP (by omega : 1 ≤ k+1) hkH
        have hord := lastUp_order hP hk hkH
        have hpk := (peak_spec hP).1
        have hsl := seg_length_le hP (lastUp hP k + 1) (lastUp hP (k+1)) (by omega) (by omega)
        dsimp only at *
        rw [hsl] at hq hcb hafter hγ
        -- orientation of the parent
        have hflP : flP = false := by
          have h1 := hcb o' (by omega)
          have h2 := hPbit (lastUp hP k + 1 + o') (by omega)
          obtain ⟨-, h3⟩ := seg_getD hP (lastUp hP k + 1) (lastUp hP (k+1)) o' (by rw [hsl]; omega)
          rw [show oP + oP' + (lastUp hP k + 1) + o' = oP + oP' + (lastUp hP k + 1 + o') by
            omega, h2, h3] at h1
          rw [hfl] at h1
          cases flP <;> simp_all
        subst hflP
        apply bulge_contra hh.1 hh.2 hprP hk hkH ha (by omega)
        · intro j hj
          obtain ⟨-, h3⟩ := seg_getD hP (lastUp hP k + 1) (lastUp hP (k+1)) (o' + j)
            (by rw [hsl]; omega)
          rw [show lastUp hP (k+1) - 2*a + j = lastUp hP k + 1 + (o' + j) by omega, ← h3]
          exact (hγ j hj).2
        · intro j hj hl
          have := hafter j hj (by omega)
          rw [show lastUp hP k + 1 + (lastUp hP (k+1) - (lastUp hP k + 1)) + j =
            lastUp hP (k+1) + j by omega] at this
          simpa using this
      · -- dent
        obtain ⟨k, hk, hkH, rfl, rfl⟩ := down_pair hab
        have hs := lastDown_spec hP hh.1.1 hk (by omega : k ≤ maxH hP)
        have hs' := lastDown_spec hP hh.1.1 (by omega : 1 ≤ k+1) hkH
        have hord := lastDown_order hP hh.1.1 hk hkH
        have hsl := seg_length_le hP (lastDown hP (k+1) + 1) (lastDown hP k) (by omega) (by omega)
        dsimp only at *
        rw [List.length_map, hsl] at hq hcb hafter hγ
        have hflP : flP = true := by
          have h1 := hcb o' (by omega)
          have h2 := hPbit (lastDown hP (k+1) + 1 + o') (by omega)
          obtain ⟨-, h3⟩ := notseg_getD hP (lastDown hP (k+1) + 1) (lastDown hP k) o'
            (by rw [List.length_map, hsl]; omega)
          rw [show oP + oP' + (lastDown hP (k+1) + 1) + o' =
            oP + oP' + (lastDown hP (k+1) + 1 + o') by omega, h2, h3] at h1
          rw [hfl] at h1
          cases flP <;> cases hP.getD (lastDown hP (k + 1) + 1 + o') false <;> simp_all
        subst hflP
        apply down_contra hh.1 hprP hk (by omega) ha (by omega)
        · intro j hj
          obtain ⟨-, h3⟩ := notseg_getD hP (lastDown hP (k+1) + 1) (lastDown hP k) (o' + j)
            (by rw [List.length_map, hsl]; omega)
          rw [show lastDown hP k - 2*a + j = lastDown hP (k+1) + 1 + (o' + j) by omega]
          have h4 := (hγ j hj).2
          rw [h3] at h4
          rw [← h4]; cases hP.getD (lastDown hP (k + 1) + 1 + (o' + j)) false <;> rfl
        · intro j hj hl
          have := hafter j hj (by omega)
          rw [show lastDown hP (k+1) + 1 + (lastDown hP k - (lastDown hP (k+1) + 1)) + j =
            lastDown hP k + j by omega] at this
          simpa using this
      · -- top dent
        have hdh := down_head hP hH
        have hs := lastDown_spec hP hh.1.1 hH le_rfl
        have hsl := seg_length_le hP (peak hP) (lastDown hP (maxH hP)) hs.1 (by omega)
        change (dns hP).headD 0 = lastDown hP (maxH hP) at hdh
        dsimp only at *
        rw [hdh] at hq hcb hafter hγ
        rw [List.length_map, hsl] at hq hcb hafter hγ
        have hflP : flP = true := by
          have h1 := hcb o' (by omega)
          have h2 := hPbit (peak hP + o') (by omega)
          obtain ⟨-, h3⟩ := notseg_getD hP (peak hP) (lastDown hP (maxH hP)) o'
            (by rw [List.length_map, hsl]; omega)
          rw [show oP + oP' + peak hP + o' = oP + oP' + (peak hP + o') by omega, h2, h3] at h1
          rw [hfl] at h1
          cases flP <;> cases hP.getD (peak hP + o') false <;> simp_all
        subst hflP
        apply down_contra hh.1 hprP hH le_rfl ha (by omega)
        · intro j hj
          obtain ⟨-, h3⟩ := notseg_getD hP (peak hP) (lastDown hP (maxH hP)) (o' + j)
            (by rw [List.length_map, hsl]; omega)
          rw [show lastDown hP (maxH hP) - 2*a + j = peak hP + (o' + j) by omega]
          have h4 := (hγ j hj).2
          rw [h3] at h4
          rw [← h4]; cases hP.getD (peak hP + (o' + j)) false <;> rfl
        · intro j hj hl
          have := hafter j hj (by omega)
          rw [show peak hP + (lastDown hP (maxH hP) - peak hP) + j =
            lastDown hP (maxH hP) + j by omega] at this
          simpa using this

end MMN.N8Step
