import MMNGliderExtract
import MMNGliderTransfer

namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing

def blockIndices (L : List Bool) : List ℕ :=
  (blocks L).flatMap fun oD => (List.range oD.2.length).map (oD.1+·)

theorem blockIndices_cons (D : List Bool) (Ds : List (List Bool)) (hD : IsDyck D) :
    blockIndices (xU (D::Ds)) =
      (List.range D.length).map (1+·) ++ (blockIndices (xU Ds)).map (D.length+1+·) := by
  simp only [blockIndices, blocks_xU_cons D Ds hD, List.flatMap_cons,
    List.flatMap_map, Function.comp_def, List.map_flatMap, List.map_map]
  congr 1
  apply List.flatMap_congr
  intro oD hoD
  apply List.map_congr_left
  intro j hj
  omega

theorem blockIndices_sublist (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) :
    (blockIndices (xU Ds)).Sublist (List.range (xU Ds).length) := by
  induction Ds with
  | nil => simp [blockIndices, blocks, xU]
  | cons D Ds ih =>
    rw [blockIndices_cons D Ds (hD D (by simp))]
    rw [xU_cons, show (false :: (D++xU Ds)).length = D.length+1+(xU Ds).length by simp; omega,
      List.range_add]
    apply List.Sublist.append
    · rw [List.range_succ_eq_map]
      simpa only [Nat.add_comm 1, Nat.succ_eq_add_one] using
        (List.sublist_cons_self 0 ((List.range D.length).map Nat.succ))
    · exact (ih (fun E hE => hD E (by simp [hE]))).map _

theorem fU_cons (D : List Bool) (Ds : List (List Bool)) :
    fU (D::Ds) = false :: (D.map not ++ fU Ds) := by simp [fU]

theorem fU_length (Ds : List (List Bool)) : (fU Ds).length = (xU Ds).length := by
  simp [fU, xU, List.length_flatten, List.map_map, Function.comp_def]

theorem getD_compl_or (D : List Bool) (j : ℕ) (hj : j < D.length) :
    D.getD j false = true ∨ (D.map not).getD j false = true := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    List.getElem?_map, Option.map_some, Option.getD_some]
  cases D[j] <;> simp

theorem blockIndices_mem (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (j : ℕ) :
    j ∈ blockIndices (xU Ds) ↔ j < (xU Ds).length ∧
      ((xU Ds).getD j false = true ∨ (fU Ds).getD j false = true) := by
  induction Ds generalizing j with
  | nil => simp [blockIndices, blocks, xU, fU]
  | cons D Ds ih =>
    rw [blockIndices_cons D Ds (hD D (by simp)), xU_cons, fU_cons]
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.getD_cons_succ, List.length_cons, List.length_append]
      by_cases hj : j < D.length
      · rw [List.getD_append _ _ _ _ hj,
          List.getD_append _ _ _ _ (by simpa using hj)]
        constructor
        · intro h
          exact ⟨by omega, getD_compl_or D j hj⟩
        · intro h
          exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,by omega⟩)
      · rw [List.getD_append_right _ _ _ _ (by omega),
          List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt hj), List.length_map]
        rw [List.mem_append, List.mem_map, List.mem_map]
        have hn : ¬ ∃ a, a ∈ List.range D.length ∧ 1+a = j+1 := by
          rintro ⟨a,ha,he⟩
          have := List.mem_range.mp ha
          omega
        simp only [hn, false_or]
        constructor
        · rintro ⟨a,ha,he⟩
          have hh := (ih (fun E hE => hD E (by simp [hE])) a).mp ha
          have heq : j-D.length = a := by omega
          rw [heq]
          exact ⟨by omega,hh.2⟩
        · rintro ⟨hl,hm⟩
          refine ⟨j-D.length, (ih (fun E hE => hD E (by simp [hE])) _).mpr ⟨by omega,hm⟩, ?_⟩
          omega

theorem word_rotate_getD {n : ℕ} [NeZero n] (x : Finset (Fin n)) (c : Fin n)
    (t : ℕ) (ht : t < n) :
    ((word x).rotate c.val).getD t false = decide (c + (t : Fin n) ∈ x) := by
  have he : (⟨t,ht⟩ : Fin n) = (t : Fin n) := by
    apply Fin.ext
    simp [Fin.val_natCast, Nat.mod_eq_of_lt ht]
  simp [word_rotate, List.getD_eq_getElem?_getD, List.getElem?_ofFn, ht, he]

theorem blockPositions_eq {n : ℕ} [NeZero n] (x : Finset (Fin n)) :
    blockPositions x = (blockIndices ((word x).rotate (cut0 x).val)).map
      (fun t : ℕ => cut0 x + (t : Fin n)) := by
  simp only [blockPositions, blockIndices, List.map_flatMap, List.map_map, Function.comp_def]

/-- The extracted block positions are exactly the cyclically matched positions. -/
theorem block_positions {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n) :
    (blockPositions x).Nodup ∧ ∀ j, j ∈ blockPositions x ↔ (j ∈ x ∨ j ∈ fac x) := by
  obtain ⟨Ds,hne,hD,hword,hfac⟩ := cut_exists x hx (cut0 x) (cut0_spec x hx).1 (cut0_spec x hx).2
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  have hsub := blockIndices_sublist Ds hD
  have hbound : ∀ t ∈ blockIndices (xU Ds), t < n := by
    intro t ht
    simpa [hlen] using List.mem_range.mp (hsub.subset ht)
  have hm : ∀ t, t < n → (t ∈ blockIndices (xU Ds) ↔
      cut0 x + (t : Fin n) ∈ x ∨ cut0 x + (t : Fin n) ∈ fac x) := by
    intro t ht
    rw [blockIndices_mem Ds hD, hlen]
    rw [← hword, ← hfac, word_rotate_getD x _ t ht, word_rotate_getD (fac x) _ t ht]
    simp [ht]
  rw [blockPositions_eq, hword]
  constructor
  · apply List.Nodup.map_on _ (List.nodup_range.sublist hsub)
    intro a ha b hb he
    have he' : (a : Fin n) = (b : Fin n) := add_left_cancel he
    have hv := congrArg Fin.val he'
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (hbound a ha), Nat.mod_eq_of_lt (hbound b hb)] using hv
  · intro j
    constructor
    · rintro hj
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
      exact (hm t (hbound t ht)).mp ht
    · intro hj
      refine List.mem_map.mpr ⟨off (cut0 x) j, ?_, add_off _ _⟩
      apply (hm _ (off_lt _ _)).mpr
      simpa [add_off] using hj

/-- T7.4: the original vertex partition target, with no unfinished dependencies. -/
theorem gliders_partition {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ((gliders x).flatMap fun g => g.A ++ g.B).Nodup ∧
      ∀ j, j ∈ (gliders x).flatMap (fun g => g.A ++ g.B) ↔ (j ∈ x ∨ j ∈ fac x) :=
  gliders_partition_of_blocks x hx (block_positions x hx)

#print axioms block_positions
#print axioms gliders_partition
end MMN.Glider
