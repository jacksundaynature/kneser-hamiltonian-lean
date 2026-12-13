import MMNGliderLists
import MMNGliderGeometry

namespace MMN.Glider
open KneserW

/-- A sorted list has no member strictly between two consecutive members. -/
theorem no_between_zip_tail {xs : List ℕ} (hs : xs.Pairwise (· < ·)) {a b c : ℕ}
    (hab : (a,b) ∈ xs.zip xs.tail) (hc : c ∈ xs) : ¬ (a < c ∧ c < b) := by
  obtain ⟨i, hi, ha, hb⟩ := mem_zip_tail hab
  obtain ⟨j,hj,hc⟩ := List.mem_iff_getElem.mp hc
  intro h
  have hrel := List.pairwise_iff_getElem.mp hs
  by_cases hji : j < i
  · have hh := hrel j i hj (by omega) hji
    rw [hc, ha] at hh
    omega
  · by_cases hij : i+1 < j
    · have hh := hrel (i+1) j hi hj hij
      rw [hb, hc] at hh
      omega
    · have he : j = i ∨ j = i+1 := by omega
      rcases he with rfl | rfl
      · rw [ha] at hc; omega
      · rw [hb] at hc; omega

/-- A hill cut at consecutive returns is strictly above its baseline internally. -/
theorem hills_primitive {D : List Bool} (hD : IsDyck D) {o : ℕ} {h : List Bool}
    (hh : (o,h) ∈ hills D) : ∀ t, 0 < t → t < h.length → 0 < hAt h t := by
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp hh
  simp only [Prod.mk.injEq] at he
  rw [← he.2]
  intro t ht htl
  have hm := List.of_mem_zip hab
  have ha := List.mem_filter.mp hm.1
  have hb := List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have hza : hAt D a = 0 := by simpa using ha.2
  have hzb : hAt D b = 0 := by simpa using hb.2
  have hbl : b ≤ D.length := by have := List.mem_range.mp hb.1; omega
  have hlt : a < b := zip_tail_lt (List.pairwise_lt_range.filter _) hab
  have hlen : (seg D a b).length = b-a := by simp [seg]; omega
  rw [hlen] at htl
  rw [hAt_seg, Nat.min_eq_left (by omega), hza, sub_zero]
  have hnonneg := hD.2 (a+t)
  change 0 ≤ hAt D (a+t) at hnonneg
  have hne : hAt D (a+t) ≠ 0 := by
    intro hz
    have hm : a+t ∈ (List.range (D.length+1)).filter (fun u => decide (hAt D u = 0)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hz]⟩
    exact no_between_zip_tail (List.pairwise_lt_range.filter _) hab hm ⟨by omega, by omega⟩
  omega

/-- The selected peak is the first point attaining the maximum. -/
theorem peak_first (l : List Bool) {t : ℕ} (ht : t < peak l) :
    hAt l t ≠ (maxH l : ℤ) := by
  have hp := peak_spec l
  have hn : (List.range (l.length+1)).find? (fun t => decide (hAt l t = (maxH l : ℤ))) ≠ none := by
    intro hn
    have := List.find?_eq_none.mp hn (peak l) (List.mem_range.mpr (by omega))
    simp [hp.2] at this
  cases hf : (List.range (l.length+1)).find? (fun t => decide (hAt l t = (maxH l : ℤ))) with
  | none => exact (hn hf).elim
  | some p =>
    have he : peak l = p := by simp [peak, hf]
    have hfirst := (List.find?_range_eq_some.mp hf).2.2 t (by omega)
    simpa using hfirst

theorem lastUp_top (l : List Bool) (hH : 1 ≤ maxH l) :
    lastUp l (maxH l) + 1 = peak l := by
  have hs := lastUp_spec l hH le_rfl
  by_contra h
  have hlt : lastUp l (maxH l)+1 < peak l := by omega
  exact peak_first l hlt hs.2.2.1

theorem lastUp_one (l : List Bool) (hl : IsDyck l) (hne : l ≠ [])
    (hpr : ∀ t, 0 < t → t < l.length → 0 < hAt l t) : lastUp l 1 = 0 := by
  have hs := lastUp_spec l le_rfl (maxH_pos hl hne)
  have hb : lastUp l 1 < l.length := hs.1.trans_le (peak_spec l).1
  have hstep := hAt_step l (lastUp l 1) hb false
  rw [hs.2.1] at hstep
  have he := hs.2.2.1
  simp only [ite_true, Nat.cast_one] at hstep he
  by_contra hn
  have := hpr (lastUp l 1) (by omega) hb
  omega

theorem lastDown_one (l : List Bool) (hl : IsDyck l) (hne : l ≠ []) :
    lastDown l 1 + 1 = l.length := by
  have hs := lastDown_spec l hl.1 le_rfl (maxH_pos hl hne)
  obtain ⟨m,hm⟩ := hl.shape hne
  have he : l.getD (l.length-1) true = false := by
    rw [hm]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append]
  have hlast : l.length-1 < l.length := by rw [hm]; simp
  have hstep := hAt_step l (l.length-1) hlast true
  have hlen : l.length-1+1 = l.length := by omega
  rw [he, hlen, hAt_length, hl.1] at hstep
  simp only [Bool.false_eq_true, ite_false] at hstep
  have hm' := hs.2.2.2.2 (l.length-1) hlast (by omega) he (by simp; omega)
  omega

end MMN.Glider
