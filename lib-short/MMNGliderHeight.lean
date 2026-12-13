import MMNGliderDefs
namespace MMN.Glider
open KneserW
@[simp] theorem hAt_zero (l : List Bool) : hAt l 0 = 0 := by simp [hAt]
@[simp] theorem hAt_length (l : List Bool) : hAt l l.length = ht l := by simp [hAt]
theorem hAt_step (l : List Bool) (t : ℕ) (ht : t < l.length) (d : Bool) :
    hAt l (t + 1) = hAt l t + if l.getD t d then 1 else -1 := by
  unfold hAt
  rw [List.take_succ_eq_append_getElem ht, KneserW.ht_append]
  simp only [KneserW.ht_cons, KneserW.ht_nil, add_zero,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
theorem ht_not (l : List Bool) : ht (l.map not) = -ht l := by
  induction l with
  | nil => simp
  | cons a l ih => cases a <;> simp [ih] <;> omega
theorem hAt_not (l : List Bool) (t : ℕ) : hAt (l.map not) t = - hAt l t := by
  simp [hAt, ← List.map_take, ht_not]
theorem hAt_seg (l : List Bool) (a b t : ℕ) :
    hAt (seg l a b) t = hAt l (a + min t (b - a)) - hAt l a := by
  have h := ht_append (l.take a) ((l.drop a).take (min t (b-a)))
  rw [← List.take_add] at h
  simp [hAt, seg, List.take_take, Nat.min_comm]
  omega
theorem ht_seg (l : List Bool) {a b : ℕ} (hab : a ≤ b) :
    ht (seg l a b) = hAt l b - hAt l a := by
  have h := ht_append (l.take a) ((l.drop a).take (b-a))
  rw [← List.take_add, Nat.add_sub_of_le hab] at h
  dsimp [seg, hAt]
  omega
theorem dyck_seg (l : List Bool) {a b : ℕ} (hab : a ≤ b)
    (heq : hAt l b = hAt l a)
    (hge : ∀ t, a ≤ t → t ≤ b → hAt l a ≤ hAt l t) : IsDyck (seg l a b) :=
  ⟨by rw [ht_seg l hab, heq]; omega, fun t => by
    have := hAt_seg l a b t; have := hge (a + min t (b-a)) (by omega) (by omega)
    unfold hAt at *; omega⟩
theorem dyck_not_seg (l : List Bool) {a b : ℕ} (hab : a ≤ b)
    (heq : hAt l b = hAt l a)
    (hle : ∀ t, a ≤ t → t ≤ b → hAt l t ≤ hAt l a) : IsDyck ((seg l a b).map not) := by
  simpa [seg, List.map_take, List.map_drop] using dyck_seg (l.map not) hab
    (by simp [hAt_not, heq]) fun t h1 h2 => by simpa [hAt_not] using hle t h1 h2
theorem up_cross (l : List Bool) (a b : ℕ) (k : ℤ) (hab : a ≤ b)
    (hb : b ≤ l.length) (ha : hAt l a < k) (hk : k ≤ hAt l b) :
    ∃ t, a ≤ t ∧ t < b ∧ l.getD t false = true ∧ hAt l (t+1) = k := by
  induction b with
  | zero => cases Nat.le_zero.1 hab; omega
  | succ b ih =>
    rcases hab.eq_or_lt with rfl | hab
    · omega
    have hs := hAt_step l b (by omega) false
    by_cases hh : k ≤ hAt l b
    · obtain ⟨t, h⟩ := ih (by omega) (by omega) hh
      exact ⟨t, h.1, by omega, h.2.2⟩
    · cases he : l.getD b false <;> simp only [he, Bool.false_eq_true, ite_true, ite_false] at hs
      · omega
      · exact ⟨b, by omega, by omega, he, by omega⟩
theorem down_cross (l : List Bool) (a b : ℕ) (k : ℤ) (hab : a ≤ b)
    (hb : b ≤ l.length) (ha : k ≤ hAt l a) (hk : hAt l b < k) :
    ∃ t, a ≤ t ∧ t < b ∧ l.getD t true = false ∧ hAt l t = k := by
  obtain ⟨t, h1, h2, h3, h4⟩ := up_cross (l.map not) a b (1-k) hab (by simpa)
    (by rw [hAt_not]; omega) (by rw [hAt_not]; omega)
  have h5 : l.getD t true = false := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : t < l.length)] using h3
  have := hAt_step l t (by omega) true
  rw [h5] at this; rw [hAt_not] at h4; simp at this
  exact ⟨t, h1, h2, h5, by omega⟩
private theorem mem_le_fold_max (xs : List ℕ) {a : ℕ} (ha : a ∈ xs) :
    a ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | h
    exacts [le_max_left _ _, le_max_of_le_right (ih h)]
private theorem fold_max_zero_or_mem (xs : List ℕ) :
    xs.foldr max 0 = 0 ∨ xs.foldr max 0 ∈ xs := by
  induction xs <;> grind
theorem hAt_le_maxH (l : List Bool) {t : ℕ} (ht : t ≤ l.length) :
    hAt l t ≤ (maxH l : ℤ) := by
  have := mem_le_fold_max ((List.range (l.length+1)).map fun t => (hAt l t).toNat)
    (List.mem_map.2 ⟨t, List.mem_range.2 (by omega), rfl⟩)
  unfold maxH; omega
theorem maxH_attained (l : List Bool) :
    ∃ t, t ≤ l.length ∧ hAt l t = (maxH l : ℤ) := by
  rcases fold_max_zero_or_mem ((List.range (l.length+1)).map fun t => (hAt l t).toNat) with h | h
  · exact ⟨0, Nat.zero_le _, by simp [maxH, h]⟩
  · obtain ⟨t, ht, he⟩ := List.mem_map.1 h
    by_cases hz : maxH l = 0
    · exact ⟨0, Nat.zero_le _, by simp [hz]⟩
    · exact ⟨t, by simp at ht; omega, by unfold maxH at *; omega⟩
theorem peak_spec (l : List Bool) : peak l ≤ l.length ∧ hAt l (peak l) = (maxH l : ℤ) := by
  obtain ⟨t, ht, he⟩ := maxH_attained l
  obtain ⟨p, hf⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2
    ⟨t, List.mem_range.2 (by omega), by simpa using he⟩ :
    ((List.range (l.length+1)).find? fun t => decide (hAt l t = (maxH l : ℤ))).isSome)
  have h1 := List.mem_of_find?_eq_some hf
  have h2 := List.find?_some hf
  simp only [peak, hf, Option.getD_some]
  simp at h1 h2
  exact ⟨by omega, h2⟩
theorem peak_pos (D : List Bool) (hH : 0 < maxH D) : 0 < peak D :=
  Nat.pos_of_ne_zero fun h => by have := (peak_spec D).2; rw [h, hAt_zero] at this; omega
theorem last_filter_range (N : ℕ) (p : ℕ → Bool) (hex : ∃ t, t < N ∧ p t = true) :
    let a := (((List.range N).filter p).getLast?).getD 0
    a < N ∧ p a = true ∧ ∀ t, t < N → p t = true → t ≤ a := by
  obtain ⟨t, ht, hp⟩ := hex
  have hn : (List.range N).filter p ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_range.2 ht, hp⟩)
  have hm := List.mem_filter.1 (List.getLast_mem hn)
  simp only [List.getLast?_eq_some_getLast hn, Option.getD_some]
  exact ⟨List.mem_range.1 hm.1, hm.2, fun t ht hp => (List.pairwise_le_range.filter p).rel_getLast
    (List.mem_filter.2 ⟨List.mem_range.2 ht, hp⟩)⟩
end MMN.Glider
