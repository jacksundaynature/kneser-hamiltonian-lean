import MMNGliderLists
import MMNGliderGeometry
namespace MMN.Glider
open KneserW
theorem hills_primitive {D : List Bool} (hD : IsDyck D) {o : ℕ} {h : List Bool}
    (hh : (o,h) ∈ hills D) : ∀ t, 0 < t → t < h.length → 0 < hAt h t := by
  obtain ⟨b, rfl, h1, h2, h3, -, h5⟩ := mem_hills hh
  intro t ht htl
  simp [seg] at htl
  rw [hAt_seg, Nat.min_eq_left (by omega), h3]
  have : 0 ≤ hAt D (o+t) := hD.2 _
  have := h5 (o+t) (by omega) (by omega)
  omega
theorem peak_first (l : List Bool) {t : ℕ} (ht : t < peak l) :
    hAt l t ≠ (maxH l : ℤ) := by
  cases hf : (List.range (l.length+1)).find? (fun t => decide (hAt l t = (maxH l : ℤ))) with
  | none => simp [peak, hf] at ht
  | some p => simpa using (List.find?_range_eq_some.1 hf).2.2 t (by simpa [peak, hf] using ht)
theorem lastUp_top (l : List Bool) (hH : 1 ≤ maxH l) :
    lastUp l (maxH l) + 1 = peak l := by
  obtain ⟨h1, -, h2, -⟩ := lastUp_spec l hH le_rfl
  by_contra h
  exact peak_first l (by omega) h2
theorem lastUp_one (l : List Bool) (hl : IsDyck l) (hne : l ≠ [])
    (hpr : ∀ t, 0 < t → t < l.length → 0 < hAt l t) : lastUp l 1 = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := lastUp_spec l le_rfl (maxH_pos hl hne)
  have h4 := h1.trans_le (peak_spec l).1
  have h5 := hAt_step l _ h4 false
  rw [h2] at h5
  by_contra hn
  have := hpr _ (by omega) h4
  simp at h5; omega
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
