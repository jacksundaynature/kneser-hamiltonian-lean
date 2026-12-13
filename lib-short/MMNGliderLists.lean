import MMNGliderHeight
namespace MMN.Glider
open KneserW
theorem mem_zip_tail {α : Type*} {xs : List α} {a b : α}
    (h : (a,b) ∈ xs.zip xs.tail) :
    ∃ i, ∃ hi : i+1 < xs.length, xs[i] = a ∧ xs[i+1] = b := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
  simp at hi he
  exact ⟨i, by omega, he⟩
theorem zip_tail_lt {xs : List ℕ} (hs : xs.Pairwise (· < ·)) {a b : ℕ}
    (h : (a,b) ∈ xs.zip xs.tail) : a < b := by
  obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail h
  exact List.pairwise_iff_getElem.1 hs _ _ _ _ (by omega)
theorem no_between_zip_tail {xs : List ℕ} (hs : xs.Pairwise (· < ·)) {a b c : ℕ}
    (hab : (a,b) ∈ xs.zip xs.tail) (hc : c ∈ xs) : ¬ (a < c ∧ c < b) := by
  obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail hab
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
  have H := List.pairwise_iff_getElem.1 hs
  intro h
  rcases Nat.lt_trichotomy j i with h' | rfl | h'
  · have := H j i hj (by omega) h'; omega
  · omega
  rcases Nat.lt_or_ge (i+1) j with h'' | h''
  · have := H _ _ hi hj h''; omega
  · obtain rfl : j = i+1 := by omega
    omega
theorem mem_hills {D : List Bool} {o : ℕ} {h : List Bool} (hh : (o,h) ∈ hills D) :
    ∃ b, h = seg D o b ∧ o < b ∧ b ≤ D.length ∧ hAt D o = 0 ∧ hAt D b = 0 ∧
      ∀ t, o < t → t < b → hAt D t ≠ 0 := by
  obtain ⟨⟨a,b⟩, hab, ⟨⟩⟩ := List.mem_map.1 hh
  have hs : ((List.range (D.length+1)).filter fun t => decide (hAt D t = 0)).Pairwise (·<·) :=
    List.pairwise_lt_range.filter _
  have hm := List.of_mem_zip hab
  have ha := List.mem_filter.1 hm.1
  have hb := List.mem_filter.1 (List.mem_of_mem_tail hm.2)
  simp at ha hb
  exact ⟨b, rfl, zip_tail_lt hs hab, by omega, ha.2, hb.2, fun t h1 h2 hz =>
    no_between_zip_tail hs hab (List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simpa⟩) ⟨h1, h2⟩⟩
theorem hills_spec {D : List Bool} (hD : IsDyck D) {o : ℕ} {h : List Bool}
    (hh : (o,h) ∈ hills D) : IsDyck h ∧ h ≠ [] := by
  obtain ⟨b, rfl, h1, h2, h3, h4, -⟩ := mem_hills hh
  exact ⟨dyck_seg D h1.le (by omega) fun t _ _ => by rw [h3]; exact hD.2 t,
    List.ne_nil_of_length_pos (by simp [seg]; omega)⟩
theorem maxH_pos {D : List Bool} (hD : IsDyck D) (hne : D ≠ []) : 1 ≤ maxH D := by
  obtain ⟨m, hm⟩ := hD.shape hne
  have := hAt_le_maxH D (t := 1) (by rw [hm]; simp)
  have : hAt D 1 = 1 := by rw [hm]; simp [hAt]
  omega
theorem up_pair {l : List Bool} {a b : ℕ}
    (hh : (a,b) ∈ ((List.range (maxH l)).map (fun j => lastUp l (j+1))).zip
      (((List.range (maxH l)).map (fun j => lastUp l (j+1))).tail)) :
    ∃ k, 1 ≤ k ∧ k+1 ≤ maxH l ∧ a = lastUp l k ∧ b = lastUp l (k+1) := by
  obtain ⟨i, hi, ha, hb⟩ := mem_zip_tail hh
  simp at hi ha hb
  exact ⟨i+1, by omega, by omega, ha.symm, hb.symm⟩
theorem down_pair {l : List Bool} {a b : ℕ}
    (hh : (a,b) ∈ ((List.range (maxH l)).reverse.map (fun j => lastDown l (j+1))).zip
      (((List.range (maxH l)).reverse.map (fun j => lastDown l (j+1))).tail)) :
    ∃ k, 1 ≤ k ∧ k+1 ≤ maxH l ∧ a = lastDown l (k+1) ∧ b = lastDown l k := by
  obtain ⟨i, hi, ha, hb⟩ := mem_zip_tail hh
  simp at hi ha hb
  exact ⟨maxH l - (i+1), by omega, by omega, by rw [← ha]; congr 1; omega,
    by rw [← hb]; congr 1; omega⟩
theorem down_head (l : List Bool) (hH : 1 ≤ maxH l) :
    ((List.range (maxH l)).reverse.map (fun j => lastDown l (j+1))).headD 0 =
      lastDown l (maxH l) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hH
  simp [hm, List.range_succ]
end MMN.Glider
