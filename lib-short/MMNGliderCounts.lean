import MMNGliderPartition
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
theorem count_r10_le : ∀ D : List Bool, (r10 D).count true ≤ D.count true
  | [] => by simp
  | [a] => by simp
  | true :: false :: t => by
    have h := count_r10_le t
    simpa using (show (r10 t).count true ≤ t.count true + 1 by omega)
  | true :: true :: t => by
    have h := count_r10_le (true :: t)
    simpa using h
  | false :: b :: t => by
    simpa using count_r10_le (b :: t)
termination_by D => D.length
theorem bq_step_le (D : List Bool) (s : ℕ) : bq (s+1) D ≤ bq s D := by
  simpa only [bq, Function.iterate_succ_apply'] using count_r10_le (r10^[s] D)
theorem sum_sub_eq {α : Type*} (xs : List α) (f g : α → ℕ)
    (h : ∀ x ∈ xs, g x ≤ f x) :
    (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp at h
    have := List.sum_le_sum h.2
    simp [ih h.2]; omega
theorem gliders_VW_of_block_identities {n : ℕ} [NeZero n] (x : Finset (Fin n))
    (hVW : ∀ D ∈ (blocks ((word x).rotate (cut0 x).val)).map Prod.snd, ∀ s,
      ((gamma D).filter fun g => decide (s < g.speed)).length = bq s D - bq (s+1) D)
    (hQ : ∀ s, Q s (word x) =
      ((blocks ((word x).rotate (cut0 x).val)).map fun oD => bq s oD.2).sum) (s : ℕ) :
    ((gliders x).filter fun g => decide (s < g.speed)).length =
      Q s (word x) - Q (s+1) (word x) := by
  rw [hQ s, hQ (s+1)]
  rw [← sum_sub_eq (blocks ((word x).rotate (cut0 x).val))
    (fun oD => bq s oD.2) (fun oD => bq (s+1) oD.2)
    (fun oD _ => bq_step_le oD.2 s)]
  simp only [gliders, List.filter_flatMap, List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun oD hoD => ?_)
  rw [← hVW oD.2 (List.mem_map.2 ⟨oD,hoD,rfl⟩) s, List.filter_map, List.length_map]
  exact congrArg _ (List.filter_congr fun q _ => Bool.eq_iff_iff.2 (by simp [GlV.speed, Gl.speed]; exact decide_eq_true_iff.symm))
end MMN.Glider
