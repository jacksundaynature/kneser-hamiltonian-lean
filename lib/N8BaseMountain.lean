import N8Mountain

/-! N8 step, part S2a: a mountain of `y` starting at height 0 is a glider. -/

namespace MMN.N8Step

open KneserW KneserFactor MMN.Glider Fin.CommRing

theorem dyck_of_prefix_of_dyck (P X : List Bool) (hD : IsDyck (P ++ X)) (h0 : ht P = 0) :
    IsDyck P := by
  refine ⟨h0, fun t => ?_⟩
  by_cases ht : t ≤ P.length
  · simpa [List.take_append, Nat.sub_eq_zero_of_le ht] using hD.2 t
  · simpa only [List.take_of_length_le (by omega : P.length ≤ t), h0] using (le_refl (0 : ℤ))

theorem dyck_of_suffix_of_dyck (P S : List Bool) (hD : IsDyck (P ++ S)) (h0 : ht P = 0) :
    IsDyck S := by
  refine ⟨by have := hD.1; rw [ht_append, h0, zero_add] at this; exact this, fun t => ?_⟩
  have := hD.2 (P.length + t)
  rwa [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, ht_append,
    h0, zero_add] at this

variable {n : ℕ} [NeZero n]

/-- Block level: a mountain whose prefix has only nonpositive suffix heights is a root glider. -/
theorem mountain_scan (a : ℕ) (ha : 0 < a) :
    ∀ (Ds : List (List Bool)) (_ : ∀ D ∈ Ds, IsDyck D) (c : Fin n) (L1 L2 : List Bool),
    xU Ds = L1 ++ mountain a ++ L2 → (∀ i, ht (L1.drop i) ≤ 0) →
    ((List.range a).map (fun j : ℕ => c + ((L1.length + j : ℕ) : Fin n)),
     (List.range a).map (fun j : ℕ => c + ((L1.length + a + j : ℕ) : Fin n))) ∈ scanGliders Ds c
  | [], _, c, L1, L2, h, _ => by
    exfalso
    have := congrArg List.length h
    simp [xU] at this
    omega
  | D :: Ds, hD, c, L1, L2, h, hsuf => by
    have hD0 := hD D (by simp)
    have hDs : ∀ E ∈ Ds, IsDyck E := fun E hE => hD E (by simp [hE])
    rw [xU_cons] at h
    rcases L1 with _ | ⟨b, L1⟩
    · exfalso
      cases a with
      | zero => omega
      | succ a => simp [mountain, List.replicate_succ] at h
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨-, h⟩ := h
    rw [List.append_assoc] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · -- the mountain lies in a later block
      have hrec := mountain_scan a ha Ds hDs (c + ((D.length + 1 : ℕ) : Fin n)) a' L2
        (by rw [← List.append_assoc] at h2; exact h2)
        (fun i => by
          have := hsuf (1 + D.length + i)
          rwa [h1, List.drop_cons (by omega), show 1 + D.length + i - 1 = D.length + i by omega,
            List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
            show D.length + i - D.length = i by omega] at this)
      simp only [scanGliders]
      apply List.mem_append_right
      have hl : (b :: L1).length = 1 + D.length + a'.length := by rw [h1]; simp; omega
      convert hrec using 3 <;> funext j <;> rw [hl] <;> push_cast <;> ring
    · -- the mountain starts inside `D`
      have hL1 : ht L1 = 0 := by
        have h1' := hsuf 1
        simp only [List.drop_succ_cons, List.drop_zero] at h1'
        have h2' := hD0.2 L1.length
        rw [h1, List.take_left' rfl] at h2'
        omega
      have hP : IsDyck L1 := dyck_of_prefix_of_dyck L1 c' (h1 ▸ hD0) hL1
      have hc' : IsDyck c' := dyck_of_suffix_of_dyck L1 c' (h1 ▸ hD0) hL1
      have hcne : c' ≠ [] := by
        rintro rfl
        rw [List.nil_append] at h2
        cases Ds with
        | nil =>
          have := congrArg List.length h2
          simp [xU] at this; omega
        | cons E Es =>
          rw [xU_cons] at h2
          cases a with
          | zero => omega
          | succ a => simp [mountain, List.replicate_succ] at h2
      obtain ⟨S, rfl⟩ : ∃ S, c' = mountain a ++ S := by
        rcases List.append_eq_append_iff.mp h2 with ⟨m', h3, -⟩ | ⟨c'', h3, -⟩
        · exact ⟨m', h3⟩
        · rcases c'' with _ | ⟨d, c''⟩
          · exact ⟨[], by simpa using h3.symm⟩
          · exfalso
            have hpr := mountain_primitive a c'.length
              (List.length_pos_iff.mpr hcne)
              (by have := congrArg List.length h3; simp at this; omega)
            have hh : hAt (mountain a) c'.length = ht c' := by
              rw [h3]; simp [hAt, List.take_left' rfl]
            rw [hh, hc'.1] at hpr
            omega
      have hS : IsDyck S := dyck_of_suffix_of_dyck (mountain a) S hc' (mountain_dyck a).1
      have hg := mountain_infix_root L1 S hP a ha
      simp only [scanGliders]
      apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨_, h1 ▸ (List.append_assoc L1 (mountain a) S).symm ▸ hg, ?_⟩
      simp only [Gl.shift, List.map_map, Function.comp_def, List.length_cons]
      congr 1 <;> apply List.map_congr_left <;> intro j _ <;> push_cast <;> ring

theorem hY_up (y : Finset (Fin n)) (hy : 2 * y.card < n) (t : Fin n) (a : ℕ)
    (h1 : ∀ j < a, t + (j : Fin n) ∈ y) : ∀ j ≤ a, hY y (t + (j : Fin n)) = hY y t + j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Nat.cast_succ, ← add_assoc, hY_succ y hy, if_pos (h1 j (by omega)), ih (by omega)]
    rfl

theorem hY_down (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (a : ℕ)
    (hz : ∀ j < a, s + (j : Fin n) ∉ y) : ∀ j ≤ a, hY y (s + (j : Fin n)) = hY y s - j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Nat.cast_succ, ← add_assoc, hY_succ y hy, if_neg (hz j (by omega)), ih (by omega)]
    omega

/-- Heights along a mountain starting at height 0. -/
theorem hY_mountain (y : Finset (Fin n)) (hy : 2 * y.card < n) (a : ℕ) (t : Fin n)
    (h0 : hY y t = 0) (h1 : ∀ j < a, t + (j : Fin n) ∈ y)
    (hz : ∀ j < a, t + ((a + j : ℕ) : Fin n) ∉ y) :
    (∀ j ≤ a, hY y (t + (j : Fin n)) = j) ∧
      ∀ j ≤ a, hY y (t + ((a + j : ℕ) : Fin n)) = a - j := by
  have hu := hY_up y hy t a h1
  refine ⟨fun j hj => by rw [hu j hj, h0, zero_add], fun j hj => ?_⟩
  have hz' : ∀ j < a, (t + (a : Fin n)) + (j : Fin n) ∉ y := by
    intro j hj; rw [add_assoc, ← Nat.cast_add]; exact hz j hj
  have hd := hY_down y hy (t + (a : Fin n)) a hz' j hj
  rw [add_assoc, ← Nat.cast_add, hu a le_rfl, h0, zero_add] at hd
  exact hd

/-- S2a. A mountain `1^a 0^a` of `y` that starts at height 0 is a glider. -/
theorem baseMountain_slowBlock (y : Finset (Fin n)) (hy : 2 * y.card < n) (a : ℕ) (ha : 0 < a)
    (t : Fin n) (h0 : hY y t = 0) (h1 : ∀ j < a, t + (j : Fin n) ∈ y)
    (hz : ∀ j < a, t + ((a + j : ℕ) : Fin n) ∉ y) : SlowBlock y a t := by
  classical
  have hH := hY_mountain y hy a t h0 h1 hz
  have hzf : ∀ j < a, t + ((a + j : ℕ) : Fin n) ∈ fac y := by
    intro j hj
    rw [mem_fac_iff_hY_pos y hy _ (hz j hj), hH.2 j hj.le]
    omega
  obtain ⟨c, hc, hcf⟩ := MMN.exists_unmatched y hy
  obtain ⟨Ds, hne, hD, hword, -⟩ := cut_exists y hy c hc hcf
  set o := off c t with ho
  have hct : c + (o : Fin n) = t := add_off c t
  have hon : o < n := off_lt c t
  have hfit : o + 2 * a ≤ n := by
    by_contra hlt
    have hj : n - o < 2 * a := by omega
    have he : t + ((n - o : ℕ) : Fin n) = c := by
      rw [← hct, add_assoc, ← Nat.cast_add, show o + (n - o) = n by omega, Fin.natCast_self,
        add_zero]
    by_cases hja : n - o < a
    · exact hc (he ▸ h1 _ hja)
    · have := hzf (n - o - a) (by omega)
      rw [show a + (n - o - a) = n - o by omega, he] at this
      exact hcf this
  set L := (word y).rotate c.val with hL
  have hlen : L.length = n := by simp [L, word]
  have hM : (L.drop o).take (2 * a) = mountain a := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hlen, mountain_length]; omega
    · intro j hj hj'
      have hj2 : j < 2 * a := by simpa only [mountain_length] using hj'
      have hh := word_rotate_getD y c (o + j) (by omega)
      rw [Nat.cast_add, ← add_assoc, hct] at hh
      have hbits : decide (t + (j : Fin n) ∈ y) = decide (j < a) := by
        by_cases hja : j < a
        · simp [h1 j hja, hja]
        · have hh := hz (j - a) (by omega)
          rw [Nat.add_sub_cancel' (by omega : a ≤ j)] at hh
          simp [hh, hja]
      have hgd : ((L.drop o).take (2 * a)).getD j false = (mountain a).getD j false := by
        rw [mountain_bit a j hj2, ← hbits, ← hh]
        simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj2, L]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hj', Option.getD_some] using hgd
  have hsplit : xU Ds = L.take o ++ mountain a ++ L.drop (o + 2 * a) := by
    rw [← hword, ← hM, List.append_assoc, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  have hsuf : ∀ i, ht ((L.take o).drop i) ≤ 0 := by
    intro i
    by_cases hi : o ≤ i
    · rw [List.drop_of_length_le (by simp; omega)]; simp
    · rw [List.drop_take]
      have hw := MMN.wsum_eq_ht y c i (o - i) (by omega)
      rw [← hL] at hw
      rw [← hw]
      have hci : c + (i : Fin n) = t - ((o - i : ℕ) : Fin n) := by
        rw [← hct, Nat.cast_sub (by omega)]; ring
      rw [hci]
      have := wsum_le_hZ y t (o - i) (by omega)
      have hz0 : hZ y t ≤ 0 := by unfold hY at h0; omega
      omega
  have hm := mountain_scan a ha Ds hD c _ _ hsplit hsuf
  have hlo : (L.take o).length = o := by simp; omega
  rw [hlo, ← atCut_xU Ds hD, ← hword] at hm
  have hperm := gliders_cut_indep y hy c hc hcf
  have hm' := hperm.mem_iff.mp hm
  obtain ⟨g, hg, hgAB⟩ := List.mem_map.mp hm'
  have hp := Prod.mk.inj hgAB
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · simp only [GlV.speed, hp.1, List.length_map, List.length_range]
  · rw [hp.1]; apply List.map_congr_left; intro j _
    rw [Nat.cast_add, ← add_assoc, hct]
  · rw [hp.2]; apply List.map_congr_left; intro j _
    rw [Nat.add_assoc, Nat.cast_add, ← add_assoc, hct]

end MMN.N8Step
