import N8Copy3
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
theorem gammaF_fuel : ∀ (f f' : ℕ) (D : List Bool), IsDyck D → D.length < f → D.length < f' →
    gammaF f D = gammaF f' D
  | 0, _, _, _, h, _ => by omega
  | _, 0, _, _, _, h => by omega
  | f+1, f'+1, D, hD, h1, h2 => by
    rw [gammaF_succ, gammaF_succ]
    refine List.flatMap_congr fun oh ho => ?_
    have hh := hills_spec hD ho
    have := hills_length_le ho
    congr 2
    refine List.flatMap_congr fun oE hE => ?_
    have := children_short oh.2 hh.1 hh.2 oE hE
    rw [gammaF_fuel f f' oE.2 (children_dyck oh.2 hh.1 hh.2 oE hE) (by omega) (by omega)]
variable {n : ℕ} [NeZero n]
theorem hill_scan (w : List Bool) (hw : IsDyck w) (hne : w ≠ [])
    (hpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t) (q : Gl) (hq : q ∈ gamma w) :
    ∀ (Ds : List (List Bool)) (_ : ∀ D ∈ Ds, IsDyck D) (c : Fin n) (L1 L2 : List Bool),
    xU Ds = L1 ++ w ++ L2 → (∀ i, ht (L1.drop i) ≤ 0) →
    (q.A.map (fun a => c + ((L1.length + a : ℕ) : Fin n)),
     q.B.map (fun b => c + ((L1.length + b : ℕ) : Fin n))) ∈ scanGliders Ds c
  | [], _, c, L1, L2, h, _ => by simp [xU, hne] at h
  | D :: Ds, hD, c, L1, L2, h, hsuf => by
    have hD0 := hD D (by simp)
    obtain ⟨m, hm⟩ := hw.shape hne
    rw [xU_cons] at h
    rcases L1 with _ | ⟨b, L1⟩
    · simp [hm] at h
    simp only [List.cons_append, List.cons.injEq, List.append_assoc] at h
    simp only [scanGliders]
    rcases List.append_eq_append_iff.mp h.2 with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · have hrec := hill_scan w hw hne hpr q hq Ds (fun E hE => hD E (by simp [hE]))
        (c + ((D.length + 1 : ℕ) : Fin n)) a' L2 (by simpa using h2) fun i => by
          have := hsuf (1 + D.length + i)
          rwa [h1, List.drop_cons (by omega), show 1 + D.length + i - 1 = D.length + i by omega,
            List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
            show D.length + i - D.length = i by omega] at this
      apply List.mem_append_right
      have hl : (b :: L1).length = 1 + D.length + a'.length := by rw [h1]; simp; omega
      convert hrec using 3 <;> funext j <;> rw [hl] <;> push_cast <;> ring
    · have hL1 : ht L1 = 0 := by
        have h1' := hsuf 1
        have h2' := hD0.2 L1.length
        rw [h1, List.take_left' rfl] at h2'
        simp at h1'
        omega
      have hP := dyck_of_prefix_of_dyck L1 c' (h1 ▸ hD0) hL1
      have hc' := dyck_of_suffix_of_dyck L1 c' (h1 ▸ hD0) hL1
      have hcne : c' ≠ [] := by
        rintro rfl
        rcases Ds with _ | ⟨E, Es⟩ <;> simp [xU, hm] at h2
      obtain ⟨S, rfl⟩ : ∃ S, c' = w ++ S := by
        rcases List.append_eq_append_iff.mp h2 with ⟨m', h3, -⟩ | ⟨_ | ⟨d, c''⟩, h3, -⟩
        · exact ⟨m', h3⟩
        · exact ⟨[], by simpa using h3.symm⟩
        · have hl3 := congrArg List.length h3
          simp at hl3
          have := hpr c'.length (List.length_pos_iff.mpr hcne) (by omega)
          rw [h3, hAt, List.take_left' rfl, hc'.1] at this
          omega
      have hh := infix_hill L1 w S hP hw hne hpr
      have := hills_length_le hh
      unfold gamma at hq
      rw [gammaF_fuel _ ((L1 ++ w ++ S).length + 1) w hw (by omega) (by omega)] at hq
      apply List.mem_append_left
      refine List.mem_map.mpr ⟨_, h1 ▸ (List.append_assoc L1 w S).symm ▸
        MMN.N8Copy.gammaF_hill_sub hh hw hpr _ q hq, ?_⟩
      simp only [Gl.shift, List.map_map, Function.comp_def, List.length_cons]
      congr 1 <;> apply List.map_congr_left <;> intro j _ <;> push_cast <;> ring
theorem wsum_eq_hAt (y : Finset (Fin n)) (t : Fin n) (w : List Bool)
    (hbits : ∀ i < w.length, (t + (i : Fin n) ∈ y ↔ w.getD i false = true)) :
    ∀ j, j ≤ w.length → wsum y t j = hAt w j
  | 0, _ => by simp [wsum_zero]
  | j+1, hj => by
    rw [wsum_succ, wsum_eq_hAt y t w hbits j (by omega), hAt_step w j (by omega) false]
    simp [sgn, hbits j (by omega)]
theorem hY_eq_hAt (y : Finset (Fin n)) (hy : 2 * y.card < n) (t : Fin n) (h0 : hY y t = 0)
    (w : List Bool) (hw : IsDyck w)
    (hbits : ∀ i < w.length, (t + (i : Fin n) ∈ y ↔ w.getD i false = true))
    (j : ℕ) (hj : j ≤ w.length) : (hY y (t + (j : Fin n)) : ℤ) = hAt w j := by
  rw [MMN.N8Copy.hY_exact y hy t j (fun i hi => by
      rw [h0, wsum_eq_hAt y t w hbits i (by omega)]; simpa [hAt] using hw.2 i),
    h0, wsum_eq_hAt y t w hbits j hj]
  simp
theorem baseHill (y : Finset (Fin n)) (hy : 2 * y.card < n) (t : Fin n) (h0 : hY y t = 0)
    (w : List Bool) (hw : IsDyck w) (hne : w ≠ [])
    (hpr : ∀ i, 0 < i → i < w.length → 0 < hAt w i)
    (hbits : ∀ i < w.length, (t + (i : Fin n) ∈ y ↔ w.getD i false = true))
    (q : Gl) (hq : q ∈ gamma w) :
    ∃ g ∈ gliders y, g.A = q.A.map (fun a : ℕ => t + (a : Fin n)) ∧
      g.B = q.B.map (fun b : ℕ => t + (b : Fin n)) := by
  classical
  have hin : ∀ i < w.length, t + (i : Fin n) ∈ y ∨ t + (i : Fin n) ∈ fac y := by
    intro i hi
    by_cases hb : w.getD i false = true
    · exact .inl ((hbits i hi).mpr hb)
    · have hny : t + (i : Fin n) ∉ y := fun h => hb ((hbits i hi).mp h)
      rw [mem_fac_iff_hY_pos y hy _ hny]
      have h1 := hY_eq_hAt y hy t h0 w hw hbits i (by omega)
      have h3 := hw.2 (i+1)
      rw [← hAt, hAt_step w i hi false] at h3
      simp only [hb, Bool.false_eq_true, ite_false] at h3
      omega
  obtain ⟨c, hc, hcf⟩ := MMN.exists_unmatched y hy
  obtain ⟨Ds, -, hD, hword, -⟩ := cut_exists y hy c hc hcf
  set o := off c t
  have hct : c + (o : Fin n) = t := add_off c t
  have hon : o < n := off_lt c t
  have hfit : o + w.length ≤ n := by
    by_contra hlt
    have he : t + ((n - o : ℕ) : Fin n) = c := by
      rw [← hct, add_assoc, ← Nat.cast_add, show o + (n - o) = n by omega, Fin.natCast_self,
        add_zero]
    rcases hin (n - o) (by omega) with h | h <;> rw [he] at h
    · exact hc h
    · exact hcf h
  set L := (word y).rotate c.val with hL
  have hlen : L.length = n := by simp [L, word]
  have hM : (L.drop o).take w.length = w := by
    refine List.ext_getElem (by simp only [List.length_take, List.length_drop, hlen]; omega)
      fun j hj hj' => ?_
    have hh := word_rotate_getD y c (o + j) (by omega)
    rw [Nat.cast_add, ← add_assoc, hct] at hh
    have hgd : ((L.drop o).take w.length).getD j false = w.getD j false := by
      rw [show ((L.drop o).take w.length).getD j false = L.getD (o + j) false by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj', L], hh]
      have := hbits j hj'
      by_cases hm : t + (j : Fin n) ∈ y <;> simp_all
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hj', Option.getD_some] using hgd
  have hm := hill_scan w hw hne hpr q hq Ds hD c _ (L.drop (o + w.length)) (by
      have h1 := List.take_append_drop w.length (L.drop o)
      rw [hM, List.drop_drop] at h1
      rw [← hword, List.append_assoc, h1, List.take_append_drop]) fun i => by
    by_cases hi : o ≤ i
    · rw [List.drop_of_length_le (by simp; omega)]; simp
    · rw [List.drop_take, ← MMN.wsum_eq_ht y c i (o - i) (by omega),
        show c + (i : Fin n) = t - ((o - i : ℕ) : Fin n) by rw [← hct, Nat.cast_sub (by omega)]; ring]
      have := wsum_le_hZ y t (o - i) (by omega)
      unfold hY at h0
      omega
  rw [show (L.take o).length = o by simp; omega, ← atCut_xU Ds hD, ← hword] at hm
  obtain ⟨g, hg, hgAB⟩ := List.mem_map.mp ((gliders_cut_indep y hy c hc hcf).mem_iff.mp hm)
  have hp := Prod.mk.inj hgAB
  refine ⟨g, hg, ?_, ?_⟩ <;> [rw [hp.1]; rw [hp.2]] <;> refine List.map_congr_left fun j _ => ?_ <;>
    rw [Nat.cast_add, ← add_assoc, hct]
theorem mountain_bits (y : Finset (Fin n)) (a : ℕ) (t : Fin n) (h1 : ∀ j < a, t + (j : Fin n) ∈ y)
    (hz : ∀ j < a, t + ((a + j : ℕ) : Fin n) ∉ y) :
    ∀ i < (mountain a).length, (t + (i : Fin n) ∈ y ↔ (mountain a).getD i false = true) := by
  intro i hi
  rw [mountain_bit a i (by simpa using hi)]
  by_cases h : i < a
  · simp [h, h1 i h]
  · have := hz (i - a) (by simp at hi; omega)
    rw [Nat.add_sub_cancel' (by omega)] at this
    simp [h, this]
theorem baseMountain_slowBlock (y : Finset (Fin n)) (hy : 2 * y.card < n) (a : ℕ) (ha : 0 < a)
    (t : Fin n) (h0 : hY y t = 0) (h1 : ∀ j < a, t + (j : Fin n) ∈ y)
    (hz : ∀ j < a, t + ((a + j : ℕ) : Fin n) ∉ y) : SlowBlock y a t := by
  have hq := mountain_infix_root [] [] (by simp [IsDyck]) a ha
  simp only [List.length_nil, MMN.N8Copy.shift_zero, List.nil_append, List.append_nil] at hq
  obtain ⟨g, hg, hA, hB⟩ := baseHill y hy t h0 _ (mountain_dyck a)
    (by simp [← List.length_pos_iff]; omega)
    (fun i h h' => mountain_primitive a i h (by simpa using h')) (mountain_bits y a t h1 hz) _ hq
  exact ⟨g, hg, by simp [GlV.speed, hA], hA, by simp [hB]⟩
end MMN.N8Step
