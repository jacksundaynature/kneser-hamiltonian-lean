import MMNGliderHeight

namespace MMN.Glider
open KneserW

/-- Consecutive members of a list have consecutive indices. -/
theorem mem_zip_tail {α : Type*} {xs : List α} {a b : α}
    (h : (a,b) ∈ xs.zip xs.tail) :
    ∃ i, ∃ hi : i+1 < xs.length, xs[i] = a ∧ xs[i+1] = b := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  have hi' : i+1 < xs.length := by
    simp only [List.length_zip, List.length_tail] at hi
    omega
  refine ⟨i, hi', ?_⟩
  simpa only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] using he

theorem zip_tail_lt {xs : List ℕ} (hs : xs.Pairwise (· < ·)) {a b : ℕ}
    (h : (a,b) ∈ xs.zip xs.tail) : a < b := by
  obtain ⟨i, hi, ha, hb⟩ := mem_zip_tail h
  have hlt := List.pairwise_iff_getElem.mp hs i (i+1) (by omega) hi (by omega)
  simpa [ha, hb] using hlt

theorem hills_spec {D : List Bool} (hD : IsDyck D) {o : ℕ} {h : List Bool}
    (hh : (o,h) ∈ hills D) : IsDyck h ∧ h ≠ [] := by
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp hh
  simp only [Prod.mk.injEq] at he
  have hm := List.of_mem_zip hab
  have hma := List.mem_filter.mp hm.1
  have hmb := List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have hza : hAt D a = 0 := by simpa using hma.2
  have hzb : hAt D b = 0 := by simpa using hmb.2
  have hbl : b ≤ D.length := by have := List.mem_range.mp hmb.1; omega
  have hlt : a < b := zip_tail_lt (List.pairwise_lt_range.filter _) hab
  have hdy : IsDyck (seg D a b) := dyck_seg D hlt.le (by omega)
    (fun t _ _ => by rw [hza]; exact hD.2 t)
  have hne : seg D a b ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp only [seg, List.length_take, List.length_drop, List.length_nil] at hh
    omega
  exact ⟨he.2 ▸ hdy, he.2 ▸ hne⟩

theorem maxH_pos {D : List Bool} (hD : IsDyck D) (hne : D ≠ []) : 1 ≤ maxH D := by
  obtain ⟨m, hm⟩ := hD.shape hne
  have h := hAt_le_maxH D (t := 1) (by rw [hm]; simp)
  have he : hAt D 1 = 1 := by rw [hm]; simp [hAt]
  rw [he] at h
  omega

/-- Adjacent entries of the up list correspond to adjacent levels. -/
theorem up_pair {l : List Bool} {a b : ℕ}
    (hh : (a,b) ∈ ((List.range (maxH l)).map (fun j => lastUp l (j+1))).zip
      (((List.range (maxH l)).map (fun j => lastUp l (j+1))).tail)) :
    ∃ k, 1 ≤ k ∧ k+1 ≤ maxH l ∧ a = lastUp l k ∧ b = lastUp l (k+1) := by
  obtain ⟨i, hi, ha, hb⟩ := mem_zip_tail hh
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range] at ha hb
  exact ⟨i+1, by omega, by omega, ha.symm, hb.symm⟩

/-- Adjacent entries of the down list correspond to decreasing adjacent levels. -/
theorem down_pair {l : List Bool} {a b : ℕ}
    (hh : (a,b) ∈ ((List.range (maxH l)).reverse.map (fun j => lastDown l (j+1))).zip
      (((List.range (maxH l)).reverse.map (fun j => lastDown l (j+1))).tail)) :
    ∃ k, 1 ≤ k ∧ k+1 ≤ maxH l ∧ a = lastDown l (k+1) ∧ b = lastDown l k := by
  obtain ⟨i, hi, ha, hb⟩ := mem_zip_tail hh
  simp only [List.length_map, List.length_reverse, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range] at ha hb
  refine ⟨maxH l - (i+1), by omega, by omega, ?_, ?_⟩
  · rw [← ha]
    congr 1
    omega
  · rw [← hb]
    congr 1
    omega

theorem down_head (l : List Bool) (hH : 1 ≤ maxH l) :
    ((List.range (maxH l)).reverse.map (fun j => lastDown l (j+1))).headD 0 =
      lastDown l (maxH l) := by
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp only [List.length_map, List.length_reverse, List.length_range]; omega)]
  simp only [Option.getD_some, List.getElem_map, List.getElem_reverse,
    List.length_range, List.getElem_range]
  congr 1
  omega

end MMN.Glider
