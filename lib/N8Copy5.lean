import N8Copy4

/-! N8 step, S4b part 5: vertex level of the base-hill lemma. -/

namespace MMN.N8Copy

open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- The `y`-walk along a window whose bits are `w`. -/
theorem wsum_eq_hAt (y : Finset (Fin n)) (t : Fin n) (w : List Bool)
    (hbits : ∀ i < w.length, (t + (i : Fin n) ∈ y ↔ w.getD i false = true)) :
    ∀ j, j ≤ w.length → wsum y t j = hAt w j
  | 0, _ => by simp [wsum_zero]
  | j+1, hj => by
    rw [wsum_succ, wsum_eq_hAt y t w hbits j (by omega), hAt_step w j (by omega) false]
    congr 1
    unfold sgn
    by_cases hb : w.getD j false = true
    · rw [if_pos ((hbits j (by omega)).mpr hb), if_pos hb]
    · have : t + (j : Fin n) ∉ y := fun h => hb ((hbits j (by omega)).mp h)
      rw [if_neg this, if_neg hb]

/-- The carry along a Dyck window starting at carry 0 is its height. -/
theorem hY_eq_hAt (y : Finset (Fin n)) (hy : 2 * y.card < n) (t : Fin n) (h0 : hY y t = 0)
    (w : List Bool) (hw : IsDyck w)
    (hbits : ∀ i < w.length, (t + (i : Fin n) ∈ y ↔ w.getD i false = true))
    (j : ℕ) (hj : j ≤ w.length) : (hY y (t + (j : Fin n)) : ℤ) = hAt w j := by
  rw [hY_exact y hy t j (fun i hi => by
      rw [h0, wsum_eq_hAt y t w hbits i (by omega)]; have := hw.2 i; simp only [hAt]; push_cast
      linarith),
    h0, wsum_eq_hAt y t w hbits j hj]
  simp

/-- General S2a: the gliders of a primitive Dyck window of `y` at carry 0 are gliders of `y`. -/
theorem baseHill (y : Finset (Fin n)) (hy : 2 * y.card < n) (t : Fin n) (h0 : hY y t = 0)
    (w : List Bool) (hw : IsDyck w) (hne : w ≠ [])
    (hpr : ∀ i, 0 < i → i < w.length → 0 < hAt w i)
    (hbits : ∀ i < w.length, (t + (i : Fin n) ∈ y ↔ w.getD i false = true))
    (q : Gl) (hq : q ∈ gamma w) :
    ∃ g ∈ gliders y, g.A = q.A.map (fun a : ℕ => t + (a : Fin n)) ∧
      g.B = q.B.map (fun b : ℕ => t + (b : Fin n)) := by
  classical
  have hwl : 0 < w.length := List.length_pos_iff.mpr hne
  -- every position of the window is a one or a matched zero of `y`
  have hin : ∀ i < w.length, t + (i : Fin n) ∈ y ∨ t + (i : Fin n) ∈ fac y := by
    intro i hi
    by_cases hb : w.getD i false = true
    · exact Or.inl ((hbits i hi).mpr hb)
    · right
      have hny : t + (i : Fin n) ∉ y := fun h => hb ((hbits i hi).mp h)
      rw [mem_fac_iff_hY_pos y hy _ hny]
      have h1 := hY_eq_hAt y hy t h0 w hw hbits i (by omega)
      have h2 := hAt_step w i hi false
      have h3 := hw.2 (i+1)
      change 0 ≤ hAt w (i+1) at h3
      rw [h2] at h3
      simp only [hb, Bool.false_eq_true, ite_false] at h3
      omega
  obtain ⟨c, hc, hcf⟩ := MMN.exists_unmatched y hy
  obtain ⟨Ds, -, hD, hword, -⟩ := cut_exists y hy c hc hcf
  set o := off c t with ho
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
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hlen]; omega
    · intro j hj hj'
      have hh := word_rotate_getD y c (o + j) (by omega)
      rw [Nat.cast_add, ← add_assoc, hct] at hh
      have hgd : ((L.drop o).take w.length).getD j false = w.getD j false := by
        have hb := hbits j hj'
        rw [show ((L.drop o).take w.length).getD j false = L.getD (o + j) false by
          simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj', L], hh]
        by_cases hm : t + (j : Fin n) ∈ y
        · rw [decide_eq_true hm, hb.mp hm]
        · have : w.getD j false = false := by
            by_contra hc'; exact hm (hb.mpr (by simpa using hc'))
          rw [decide_eq_false hm, this]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hj', Option.getD_some] using hgd
  have hsplit : xU Ds = L.take o ++ w ++ L.drop (o + w.length) := by
    have h1 : L = L.take o ++ ((L.drop o).take w.length ++ (L.drop o).drop w.length) := by
      rw [List.take_append_drop, List.take_append_drop]
    have h2 : (L.drop o).drop w.length = L.drop (o + w.length) := by
      simp [List.drop_drop, Nat.add_comm]
    rw [hM, h2] at h1
    rw [← hword, List.append_assoc]; exact h1
  have hsuf : ∀ i, ht ((L.take o).drop i) ≤ 0 := by
    intro i
    by_cases hi : o ≤ i
    · rw [List.drop_of_length_le (by simp; omega)]; simp
    · rw [List.drop_take]
      have hw' := MMN.wsum_eq_ht y c i (o - i) (by omega)
      rw [← hL] at hw'
      rw [← hw']
      have hci : c + (i : Fin n) = t - ((o - i : ℕ) : Fin n) := by
        rw [← hct, Nat.cast_sub (by omega)]; ring
      rw [hci]
      have := wsum_le_hZ y t (o - i) (by omega)
      have hz0 : hZ y t ≤ 0 := by unfold hY at h0; omega
      omega
  have hm := hill_scan w hw hne hpr q hq Ds hD c _ _ hsplit hsuf
  have hlo : (L.take o).length = o := by simp; omega
  rw [hlo, ← atCut_xU Ds hD, ← hword] at hm
  have hperm := gliders_cut_indep y hy c hc hcf
  obtain ⟨g, hg, hgAB⟩ := List.mem_map.mp (hperm.mem_iff.mp hm)
  have hp := Prod.mk.inj hgAB
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hp.1]; apply List.map_congr_left; intro j _
    rw [Nat.cast_add, ← add_assoc, hct]
  · rw [hp.2]; apply List.map_congr_left; intro j _
    rw [Nat.cast_add, ← add_assoc, hct]

end MMN.N8Copy
