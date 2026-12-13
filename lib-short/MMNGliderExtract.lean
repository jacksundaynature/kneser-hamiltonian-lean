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
  refine Bool.eq_false_iff.2 fun hs => ?_
  have hh := (isSep_iff _ _).mp hs 1 (by omega)
  have hd := hD.2 t
  simp only [hAt, List.take_succ_cons, ht_cons, Bool.false_eq_true, if_false,
    List.take_zero, ht_nil, add_zero] at hh
  rw [List.take_append_of_le_length (by omega)] at hh
  omega
theorem isSep_prepend_tail (D L : List Bool) (hD : IsDyck D) (t : ℕ) :
    isSep (false :: (D ++ L)) (D.length + 1 + t) = isSep L t := by
  rw [Bool.eq_iff_iff, isSep_iff, isSep_iff, show D.length+1+t+1 = D.length+1+(t+1) by omega,
    hAt_prepend_dyck D L hD]
  refine ⟨fun hs u hu => ?_, fun hs u hu => ?_⟩
  · have := hs (D.length+1+u) (by omega); rw [hAt_prepend_dyck D L hD] at this; omega
  rcases Nat.lt_or_ge u (D.length+1) with hb | hb
  · have := hs 0 (by omega)
    rcases u with _ | u
    · rw [hAt_zero] at this ⊢; omega
    · have : 0 ≤ ht (D.take u) := hD.2 u
      simp only [hAt, List.take_succ_cons, ht_cons, Bool.false_eq_true, if_false, List.take_zero,
        ht_nil, List.take_append_of_le_length (by omega : u ≤ D.length)] at *
      omega
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hb
    have := hs v (by omega); rw [hAt_prepend_dyck D L hD]; omega
def sepEnds (L : List Bool) : List ℕ :=
  (List.range L.length).filter (isSep L) ++ [L.length]
theorem sepEnds_prepend (D L : List Bool) (hD : IsDyck D) :
    sepEnds (false :: (D ++ L)) =
      0 :: (sepEnds L).map (D.length + 1 + ·) := by
  have hprefix : (List.range (D.length+1)).filter (isSep (false :: (D++L))) = [0] := by
    rw [List.range_succ_eq_map, List.filter_cons]
    simp only [isSep_prepend_zero, ↓reduceIte, List.cons.injEq, true_and]
    refine List.filter_eq_nil_iff.2 fun a ha => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    simp [isSep_prepend_inside D L hD (b+1) (by omega) (by simpa using hb)]
  unfold sepEnds
  rw [show (false :: (D++L)).length = D.length+1+L.length by simp; omega,
    List.range_add, List.filter_append, hprefix, List.filter_map]
  rw [show isSep (false :: (D++L)) ∘ (D.length+1+·) = isSep L from
    funext (isSep_prepend_tail D L hD)]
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
  obtain ⟨ss, hs⟩ := List.head?_eq_some_iff.1 hh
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
theorem blocks_xU_words (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) :
    (blocks (xU Ds)).map Prod.snd = Ds := by
  induction Ds with
  | nil => simp [blocks, xU]
  | cons D Ds ih =>
    simp at hD
    simp [blocks_xU_cons D Ds hD.1, Function.comp_def, ih hD.2]
theorem block_Q {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n) (s : ℕ) :
    Q s (word x) =
      ((blocks ((word x).rotate (cut0 x).val)).map fun oD => bq s oD.2).sum := by
  obtain ⟨Ds,hne,hD,hword,_⟩ := cut_exists x hx (cut0 x) (cut0_spec x hx).1 (cut0_spec x hx).2
  have hq : Q s (word x) = Q s (xU Ds) := hword ▸ Q_isRotated s ⟨(cut0 x).val, rfl⟩
  rw [hword]
  rw [hq, Q_xU s Ds hne hD]
  conv_lhs => rw [← blocks_xU_words Ds hD]
  simp [Function.comp_def, bq]
end MMN.Glider
