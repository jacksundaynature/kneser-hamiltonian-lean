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
  simpa [hAt, seg, List.take_take, Nat.min_comm] using (show
    ht ((l.drop a).take (min t (b-a))) =
      ht (l.take (a + min t (b-a))) - ht (l.take a) by omega)

theorem ht_seg (l : List Bool) {a b : ℕ} (hab : a ≤ b) :
    ht (seg l a b) = hAt l b - hAt l a := by
  have h := ht_append (l.take a) ((l.drop a).take (b-a))
  rw [← List.take_add, Nat.add_sub_of_le hab] at h
  dsimp [seg, hAt]
  omega

theorem dyck_seg (l : List Bool) {a b : ℕ} (hab : a ≤ b)
    (heq : hAt l b = hAt l a)
    (hge : ∀ t, a ≤ t → t ≤ b → hAt l a ≤ hAt l t) : IsDyck (seg l a b) := by
  refine ⟨by rw [ht_seg l hab, heq]; omega, ?_⟩
  intro t
  change 0 ≤ hAt (seg l a b) t
  rw [hAt_seg]
  have := hge (a + min t (b-a)) (by omega) (by omega)
  omega

theorem dyck_not_seg (l : List Bool) {a b : ℕ} (hab : a ≤ b)
    (heq : hAt l b = hAt l a)
    (hle : ∀ t, a ≤ t → t ≤ b → hAt l t ≤ hAt l a) : IsDyck ((seg l a b).map not) := by
  refine ⟨by rw [ht_not, ht_seg l hab, heq]; omega, ?_⟩
  intro t
  change 0 ≤ hAt ((seg l a b).map not) t
  rw [hAt_not, hAt_seg]
  have := hle (a + min t (b-a)) (by omega) (by omega)
  omega

/-- A unit-step path crossing upward through an integer level has an up-step into it. -/
theorem up_cross (l : List Bool) (a b : ℕ) (k : ℤ) (hab : a ≤ b)
    (hb : b ≤ l.length) (ha : hAt l a < k) (hk : k ≤ hAt l b) :
    ∃ t, a ≤ t ∧ t < b ∧ l.getD t false = true ∧ hAt l (t+1) = k := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    omega
  | succ b ih =>
    have hab' : a ≤ b := by
      by_contra h
      have : a = b+1 := by omega
      subst a; omega
    by_cases hh : k ≤ hAt l b
    · obtain ⟨t, h1, h2, h3, h4⟩ := ih hab' (by omega) hh
      exact ⟨t, h1, by omega, h3, h4⟩
    · have hs := hAt_step l b (by omega) false
      cases he : l.getD b false with
      | false => simp only [he, Bool.false_eq_true, ite_false] at hs; omega
      | true =>
        simp only [he, ite_true] at hs
        exact ⟨b, hab', by omega, he, by omega⟩

/-- The analogous downward crossing. -/
theorem down_cross (l : List Bool) (a b : ℕ) (k : ℤ) (hab : a ≤ b)
    (hb : b ≤ l.length) (ha : k ≤ hAt l a) (hk : hAt l b < k) :
    ∃ t, a ≤ t ∧ t < b ∧ l.getD t true = false ∧ hAt l t = k := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    omega
  | succ b ih =>
    have hab' : a ≤ b := by
      by_contra h
      have : a = b+1 := by omega
      subst a; omega
    by_cases hh : hAt l b < k
    · obtain ⟨t, h1, h2, h3, h4⟩ := ih hab' (by omega) hh
      exact ⟨t, h1, by omega, h3, h4⟩
    · have hs := hAt_step l b (by omega) true
      cases he : l.getD b true with
      | false =>
        simp only [he, Bool.false_eq_true, ite_false] at hs
        exact ⟨b, hab', by omega, he, by omega⟩
      | true => simp only [he, ite_true] at hs; omega

private theorem mem_le_fold_max (xs : List ℕ) {a : ℕ} (ha : a ∈ xs) :
    a ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    simp only [List.foldr_cons]
    rcases ha with rfl | ha
    · exact Nat.le_max_left _ _
    · exact (ih ha).trans (Nat.le_max_right _ _)

private theorem fold_max_zero_or_mem (xs : List ℕ) :
    xs.foldr max 0 = 0 ∨ xs.foldr max 0 ∈ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    by_cases h : xs.foldr max 0 ≤ x
    · right; rw [max_eq_left h]; simp
    · rw [max_eq_right (by omega : x ≤ xs.foldr max 0)]
      rcases ih with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem hAt_le_maxH (l : List Bool) {t : ℕ} (ht : t ≤ l.length) :
    hAt l t ≤ (maxH l : ℤ) := by
  have h := mem_le_fold_max
    ((List.range (l.length+1)).map fun t => (hAt l t).toNat)
    (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩)
  change (hAt l t).toNat ≤ maxH l at h
  omega

theorem maxH_attained (l : List Bool) :
    ∃ t, t ≤ l.length ∧ hAt l t = (maxH l : ℤ) := by
  rcases fold_max_zero_or_mem ((List.range (l.length+1)).map fun t => (hAt l t).toNat) with h | h
  · exact ⟨0, Nat.zero_le _, by simp [maxH, h]⟩
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    have ht' : t ≤ l.length := by have := List.mem_range.mp ht; omega
    by_cases hz : maxH l = 0
    · exact ⟨0, Nat.zero_le _, by simp [hz]⟩
    · exact ⟨t, ht', by change (hAt l t).toNat = maxH l at he; omega⟩

theorem peak_spec (l : List Bool) : peak l ≤ l.length ∧ hAt l (peak l) = (maxH l : ℤ) := by
  obtain ⟨t, ht, he⟩ := maxH_attained l
  have hn : (List.range (l.length+1)).find? (fun t => decide (hAt l t = (maxH l : ℤ))) ≠ none := by
    intro hn
    have hf := List.find?_eq_none.mp hn
    have := hf t (List.mem_range.mpr (by omega))
    simp [he] at this
  cases hf : (List.range (l.length+1)).find? (fun t => decide (hAt l t = (maxH l : ℤ))) with
  | none => exact (hn hf).elim
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [List.mem_range] at hp
    simp only [decide_eq_true_eq] at he
    simp [peak, hf, he, Nat.le_of_lt_succ hp]

/-- The last member selected from a range satisfies the predicate and is maximal. -/
theorem last_filter_range (N : ℕ) (p : ℕ → Bool) (hex : ∃ t, t < N ∧ p t = true) :
    let a := (((List.range N).filter p).getLast?).getD 0
    a < N ∧ p a = true ∧ ∀ t, t < N → p t = true → t ≤ a := by
  let xs := (List.range N).filter p
  have hn : xs ≠ [] := by
    obtain ⟨t, ht, hp⟩ := hex
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr ht, hp⟩)
  have hm := List.getLast_mem hn
  have hm' := List.mem_filter.mp hm
  have hs : xs.Pairwise (· ≤ ·) := List.pairwise_le_range.filter p
  change (xs.getLast?).getD 0 < N ∧ _
  rw [List.getLast?_eq_some_getLast hn]
  simp only [Option.getD_some]
  refine ⟨List.mem_range.mp hm'.1, hm'.2, ?_⟩
  intro t ht hp
  exact hs.rel_getLast (List.mem_filter.mpr ⟨List.mem_range.mpr ht, hp⟩)

end MMN.Glider
