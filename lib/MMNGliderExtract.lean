import MMNGliderBlocks

namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing

theorem hAt_prepend_dyck (D L : List Bool) (hD : IsDyck D) (u : ℕ) :
    hAt (false :: (D ++ L)) (D.length + 1 + u) = -1 + hAt L u := by
  rw [show D.length + 1 + u = (D.length + u) + 1 by omega]
  simp [hAt, List.take_append, List.take_of_length_le (Nat.le_add_right D.length u), ht_append, hD.1]

theorem isSep_prepend_zero (D L : List Bool) :
    isSep (false :: (D ++ L)) 0 = true := by
  simp [isSep, hAt]

theorem isSep_prepend_inside (D L : List Bool) (hD : IsDyck D)
    (t : ℕ) (ht : 0 < t) (htD : t < D.length + 1) :
    isSep (false :: (D ++ L)) t = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  have hh := (isSep_iff _ _).mp hs 1 (by omega)
  have hd := hD.2 t
  simp only [hAt, List.take_succ_cons, ht_cons, Bool.false_eq_true, if_false,
    List.take_zero, ht_nil, add_zero] at hh
  rw [List.take_append_of_le_length (by omega)] at hh
  omega

theorem isSep_prepend_tail (D L : List Bool) (hD : IsDyck D) (t : ℕ) :
    isSep (false :: (D ++ L)) (D.length + 1 + t) = isSep L t := by
  apply Bool.eq_iff_iff.mpr
  rw [isSep_iff, isSep_iff]
  constructor
  · intro hs u hu
    have hh := hs (D.length+1+u) (by omega)
    rw [show D.length+1+t+1 = D.length+1+(t+1) by omega,
      hAt_prepend_dyck D L hD, hAt_prepend_dyck D L hD] at hh
    omega
  · intro hs u hu
    rw [show D.length+1+t+1 = D.length+1+(t+1) by omega,
      hAt_prepend_dyck D L hD]
    by_cases hb : D.length + 1 ≤ u
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hb
      rw [hAt_prepend_dyck D L hD]
      have hh := hs v (by omega)
      omega
    · have hh := hs 0 (by omega)
      rw [hAt_zero] at hh
      cases u with
      | zero => simp only [hAt_zero]; omega
      | succ u =>
        change ht (L.take (t+1)) < 0 at hh
        have hd := hD.2 u
        simp only [hAt, List.take_succ_cons, ht_cons, Bool.false_eq_true, if_false]
        rw [List.take_append_of_le_length (by omega)]
        omega

def sepEnds (L : List Bool) : List ℕ :=
  (List.range L.length).filter (isSep L) ++ [L.length]

theorem sepEnds_prepend (D L : List Bool) (hD : IsDyck D) :
    sepEnds (false :: (D ++ L)) =
      0 :: (sepEnds L).map (D.length + 1 + ·) := by
  have hprefix : (List.range (D.length+1)).filter (isSep (false :: (D++L))) = [0] := by
    rw [List.range_succ_eq_map, List.filter_cons]
    simp only [isSep_prepend_zero, ↓reduceIte]
    congr 1
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    simp only [isSep_prepend_inside D L hD (b+1) (by omega) (by
      have := List.mem_range.mp hb; omega), Bool.false_eq_true, not_false_eq_true]
  unfold sepEnds
  rw [show (false :: (D++L)).length = D.length+1+L.length by simp; omega,
    List.range_add, List.filter_append, hprefix, List.filter_map]
  have hp : (isSep (false :: (D++L))) ∘ (D.length+1+·) = isSep L := by
    funext t
    exact isSep_prepend_tail D L hD t
  rw [hp]
  simp

theorem sepEnds_xU_head (Ds : List (List Bool)) : (sepEnds (xU Ds)).head? = some 0 := by
  cases Ds with
  | nil => simp [sepEnds, xU]
  | cons D Ds =>
    rw [xU_cons]
    unfold sepEnds
    rw [show (false :: (D++xU Ds)).length = (D++xU Ds).length+1 from rfl,
      List.range_succ_eq_map, List.filter_cons]
    simp [isSep_prepend_zero]

theorem seg_prepend_tail (D L : List Bool) (a b : ℕ) :
    seg (false :: (D++L)) (D.length+1+a) (D.length+1+b) = seg L a b := by
  unfold seg
  rw [show D.length+1+b-(D.length+1+a) = b-a by omega,
    show D.length+1+a = (D.length+a)+1 by omega, List.drop_succ_cons,
    List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right D.length a)]
  simp

theorem blocks_xU_cons (D : List Bool) (Ds : List (List Bool)) (hD : IsDyck D) :
    blocks (xU (D::Ds)) = (1,D) ::
      (blocks (xU Ds)).map (fun oE => (D.length+1+oE.1, oE.2)) := by
  have hh := sepEnds_xU_head Ds
  obtain ⟨ss, hs⟩ : ∃ ss, sepEnds (xU Ds) = 0::ss := by
    cases he : sepEnds (xU Ds) with
    | nil => simp [he] at hh
    | cons a ss => exact ⟨ss, by simpa [he] using hh⟩
  change ((sepEnds (xU (D::Ds))).zip (sepEnds (xU (D::Ds))).tail).map _ = _
  rw [xU_cons, sepEnds_prepend D (xU Ds) hD, hs]
  simp only [List.map_cons, Nat.add_zero, List.tail_cons, List.zip_cons_cons, List.map_cons]
  congr 1
  · simp [seg]
  · change (((0::ss).map (D.length+1+·)).zip (ss.map (D.length+1+·))).map _ = _
    rw [List.zip_map, List.map_map]
    change _ = (((sepEnds (xU Ds)).zip (sepEnds (xU Ds)).tail).map _).map _
    rw [hs, List.tail_cons, List.map_map]
    apply List.map_congr_left
    intro ab hab
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
    rw [show D.length+1+ab.1+1 = D.length+1+(ab.1+1) by omega,
      seg_prepend_tail]

/-- The fixed executable extraction recovers every block, including empty blocks. -/
theorem blocks_xU_words (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) :
    (blocks (xU Ds)).map Prod.snd = Ds := by
  induction Ds with
  | nil => simp [blocks, xU]
  | cons D Ds ih =>
    rw [blocks_xU_cons D Ds (hD D (by simp))]
    simp only [List.map_cons, List.map_map, Function.comp_def]
    rw [ih (fun E hE => hD E (by simp [hE]))]

/-- The cyclic deletion count is the sum of the extracted blocks' linear counts. -/
theorem block_Q {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n) (s : ℕ) :
    Q s (word x) =
      ((blocks ((word x).rotate (cut0 x).val)).map fun oD => bq s oD.2).sum := by
  obtain ⟨Ds,hne,hD,hword,_⟩ := cut_exists x hx (cut0 x) (cut0_spec x hx).1 (cut0_spec x hx).2
  rw [hword]
  have hq : Q s (word x) = Q s (xU Ds) := by
    rw [← hword]
    exact Q_isRotated s ⟨(cut0 x).val, rfl⟩
  rw [hq, Q_xU s Ds hne hD]
  change (Ds.map (fun D => (r10^[s] D).count true)).sum = _
  simpa only [List.map_map, Function.comp_def, bq] using
    congrArg (fun Es : List (List Bool) => (Es.map (fun D => (r10^[s] D).count true)).sum)
      (blocks_xU_words Ds hD).symm

#print axioms blocks_xU_words
#print axioms block_Q
end MMN.Glider
