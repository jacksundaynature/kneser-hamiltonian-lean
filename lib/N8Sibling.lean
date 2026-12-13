import N8Node

/-! N8 step, S2d at the level of one block: a mountain right after a non-inverted mountain hill
of a node is again a mountain hill of a node. -/

namespace MMN.N8Step

open KneserW MMN.Glider

theorem lt_peak (l : List Bool) {t : ℕ} (ht : t < peak l) : hAt l t < maxH l := by
  have hle : t ≤ l.length := by have := (peak_spec l).1; omega
  have h1 := hAt_le_maxH l hle
  rcases lt_or_eq_of_le h1 with h | h
  · exact h
  · exfalso
    cases hf : (List.range (l.length+1)).find? (fun t => decide (hAt l t = (maxH l : ℤ))) with
    | none =>
      have := List.find?_eq_none.mp hf t (List.mem_range.mpr (by omega))
      simp [h] at this
    | some p =>
      have hp : peak l = p := by simp [peak, hf]
      rw [hp] at ht
      obtain ⟨-, i, hi, hgi, hall⟩ := List.find?_eq_some_iff_getElem.mp hf
      simp only [List.getElem_range] at hgi
      subst hgi
      have := hall t ht
      simp only [List.getElem_range] at this
      simp [h] at this

theorem take_eq_of_bits (l M : List Bool) (t : ℕ) (hl : t ≤ l.length) (hM : t ≤ M.length)
    (hb : ∀ j < t, l.getD j false = M.getD j false) : l.take t = M.take t := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have := hb i (by simp at h1; omega)
    simp only [List.length_take] at h1 h2
    simp only [List.getElem_take]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < l.length),
      List.getElem?_eq_getElem (by omega : i < M.length)] using this

theorem hAt_add (l M : List Bool) (s t : ℕ) (hst : s + t ≤ l.length) (htM : t ≤ M.length)
    (hb : ∀ j < t, l.getD (s+j) false = M.getD j false) : hAt l (s+t) = hAt l s + hAt M t := by
  unfold hAt
  rw [List.take_add, ht_append]
  congr 1
  rw [take_eq_of_bits (l.drop s) M t (by simp; omega) htM (fun j hj => by
    rw [← hb j hj]; simp [List.getD_eq_getElem?_getD, List.getElem?_drop])]

theorem hAt_add_not (l M : List Bool) (s t : ℕ) (hst : s + t ≤ l.length) (htM : t ≤ M.length)
    (hb : ∀ j < t, l.getD (s+j) false = !(M.getD j false)) :
    hAt l (s+t) = hAt l s - hAt M t := by
  have := hAt_add l (M.map not) s t hst (by simpa using htM) (fun j hj => by
    rw [hb j hj, getD_map_not _ (by omega)])
  rw [this, hAt_not]; ring

theorem mountain_getD (a j : ℕ) : (mountain a).getD j false = decide (j < a) := by
  by_cases h : j < 2*a
  · exact mountain_bit a j h
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp; omega

/-- A hill whose letters start like a mountain is that mountain. -/
theorem hill_is_mountain {W : List Bool} (hW : IsDyck W) {e : ℕ} {h : List Bool}
    (ho : (e, h) ∈ hills W) {a : ℕ} (ha : 0 < a)
    (hb : ∀ j < 2*a, j < h.length → h.getD j false = decide (j < a)) : h = mountain a := by
  have hh := hills_spec hW ho
  have hpr := hills_primitive hW ho
  have hcmp : ∀ t, t ≤ h.length → t ≤ 2*a → hAt h t = hAt (mountain a) t := by
    intro t h1 h2
    unfold hAt
    rw [take_eq_of_bits h (mountain a) t h1 (by simp; omega) (fun j hj => by
      rw [hb j (by omega) (by omega), mountain_getD])]
  have hm : 2*a ≤ h.length := by
    by_contra hlt
    have h1 := hcmp h.length le_rfl (by omega)
    rw [hAt_length, hh.1.1] at h1
    have := mountain_primitive a h.length (List.length_pos_iff.mpr hh.2) (by omega)
    omega
  have hm2 : h.length = 2*a := by
    by_contra hne
    have h1 := hcmp (2*a) hm le_rfl
    have h2 : hAt (mountain a) (2*a) = 0 := by rw [mountain_height]; simp; omega
    have := hpr (2*a) (by omega) (by omega)
    omega
  apply List.ext_getElem (by simp [hm2])
  intro j h1 h2
  have := hb j (by simp at h2; omega) h1
  have e1 : h.getD j false = h[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  have e2 : (mountain a).getD j false = (mountain a)[j] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rw [← e1, ← e2, this, mountain_getD]

theorem next_in_sorted : ∀ (xs : List ℕ), xs.Pairwise (· < ·) → ∀ {b c : ℕ}, b ∈ xs → c ∈ xs →
    b < c → ∃ d, (b, d) ∈ xs.zip xs.tail
  | [], _, _, _, hb, _, _ => by simp at hb
  | x :: xs, hs, b, c, hb, hc, hbc => by
    have hp := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hb with rfl | hb'
    · cases xs with
      | nil => simp at hc; omega
      | cons y ys => exact ⟨y, by simp⟩
    · have hc' : c ∈ xs := by
        rcases List.mem_cons.mp hc with rfl | hc'
        · have := hp.1 b hb'; omega
        · exact hc'
      obtain ⟨d, hd⟩ := next_in_sorted xs hp.2 hb' hc' hbc
      cases xs with
      | nil => simp at hb'
      | cons y ys => exact ⟨d, List.mem_cons_of_mem _ hd⟩

/-- Hills are consecutive. -/
theorem hills_next {W : List Bool} (hW : IsDyck W) {o : ℕ} {h : List Bool}
    (ho : (o, h) ∈ hills W) (hlt : o + h.length < W.length) :
    ∃ h', (o + h.length, h') ∈ hills W := by
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp ho
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hm := List.of_mem_zip hab
  have hmb := List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have hbl : b ≤ W.length := by have := List.mem_range.mp hmb.1; omega
  have hlt' : a < b := zip_tail_lt (List.pairwise_lt_range.filter _) hab
  have hlen : (seg W a b).length = b - a := seg_length_le W a b hlt'.le hbl
  rw [hlen, show a + (b - a) = b by omega]
  have hW0 : W.length ∈ (List.range (W.length+1)).filter fun t => decide (hAt W t = 0) := by
    simp [hW.1]
  obtain ⟨d, hd⟩ := next_in_sorted _ (List.pairwise_lt_range.filter _)
    (List.mem_of_mem_tail hm.2) hW0 (by rw [hlen] at hlt; omega)
  exact ⟨seg W b d, List.mem_map.mpr ⟨(b, d), hd, rfl⟩⟩

theorem hills_end {W : List Bool} {o : ℕ} {h : List Bool} (ho : (o, h) ∈ hills W)
    (hne : h ≠ []) : o + h.length ≤ W.length := by
  have := (hill_getD W ho (h.length - 1) (by have := List.length_pos_iff.mpr hne; omega)).1
  have := List.length_pos_iff.mpr hne
  omega

end MMN.N8Step
