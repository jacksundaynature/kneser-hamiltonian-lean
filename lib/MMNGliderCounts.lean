import MMNGliderPartition

namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing

/-- One linear deletion round never increases the number of ones. -/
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

/-- Pointwise domination justifies subtraction after summing the block counts. -/
theorem sum_sub_eq {α : Type*} (xs : List α) (f g : α → ℕ)
    (h : ∀ x ∈ xs, g x ≤ f x) :
    (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ xs, g x ≤ f x := fun x hx => h x (by simp [hx])
    have hs : (xs.map g).sum ≤ (xs.map f).sum := List.sum_le_sum ht
    simp only [List.map_cons, List.sum_cons]
    rw [ih ht]
    omega

/-- A precise reduction for T7.5: only the Dyck VW theorem and the block Q identity remain. -/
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
  apply congrArg List.sum
  apply List.map_congr_left
  intro oD hoD
  have hv := hVW oD.2 (List.mem_map.mpr ⟨oD,hoD,rfl⟩) s
  simp only [List.filter_map, List.length_map]
  calc
    _ = ((gamma oD.2).filter fun g => decide (s < g.speed)).length := by
      congr 1
      apply List.filter_congr
      intro q hq
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_def, decide_eq_true_eq, GlV.speed, Gl.speed, List.length_map]
      exact Iff.of_eq (decide_eq_true_eq (p := s < q.A.length)).symm
    _ = _ := hv

#print axioms count_r10_le
#print axioms bq_step_le
#print axioms gliders_VW_of_block_identities

end MMN.Glider
