import MMNGliderCounts
namespace MMN.Glider
open KneserW
theorem seg_append (D : List Bool) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    seg D a b ++ seg D b c = seg D a c := by
  unfold seg
  have he : D.drop b = (D.drop a).drop (b-a) := by
    rw [List.drop_drop, Nat.add_sub_of_le hab]
  rw [he, ← List.take_add]
  congr 1
  omega
theorem adjacent_segs (D : List Bool) (xs : List ℕ) (a b : ℕ)
    (hs : (a::xs).Pairwise (· ≤ ·)) (he : (a::xs).getLast? = some b) :
    (((a::xs).zip xs).map fun ab => seg D ab.1 ab.2).flatten = seg D a b :=
  telescope (seg D) (fun _ _ _ => seg_append D) (by simp [seg]) xs a b hs he
theorem hills_flatten (D : List Bool) (hD : IsDyck D) :
    ((hills D).map Prod.snd).flatten = D :=
  (hills_telescope D hD.1 (seg D) (fun _ _ _ => seg_append D) (by simp [seg]) Prod.snd
    fun _ _ _ => rfl).trans (by simp [seg])
theorem dyck_flatten (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) :
    IsDyck Ds.flatten := by
  induction Ds with
  | nil => simp [IsDyck]
  | cons D Ds ih => simp at hD; exact dyck_append hD.1 (ih hD.2)
theorem bq_flatten (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (s : ℕ) :
    bq s Ds.flatten = (Ds.map (bq s)).sum := by
  induction Ds with
  | nil => simp [bq, iterate_r10_nil]
  | cons D Ds ih => simp at hD; simp [bq_append hD.1 (dyck_flatten Ds hD.2), ih hD.2]
theorem bq_hills (D : List Bool) (hD : IsDyck D) (s : ℕ) :
    bq s D = ((hills D).map fun oh => bq s oh.2).sum := by
  have hh := bq_flatten ((hills D).map Prod.snd) (fun E hE => by
    obtain ⟨oh,ho,rfl⟩ := List.mem_map.1 hE; exact (hills_spec hD ho).1) s
  rwa [hills_flatten D hD, List.map_map] at hh
def speedMass (s : ℕ) (gs : List Gl) : ℕ := (gs.map fun g => g.speed-s).sum
theorem speedMass_shift (s o : ℕ) (gs : List Gl) :
    speedMass s (gs.map (Gl.shift o)) = speedMass s gs := by
  simp [speedMass, List.map_map, Function.comp_def]
theorem speedMass_flatMap {α : Type*} (s : ℕ) (xs : List α) (f : α → List Gl) :
    speedMass s (xs.flatMap f) = (xs.map fun x => speedMass s (f x)).sum := by
  induction xs <;> simp_all [speedMass]
theorem gammaF_mass_of_hill_identity
    (hframe : ∀ (D : List Bool), IsDyck D → D ≠ [] →
      (∀ t, 0 < t → t < D.length → 0 < hAt D t) → ∀ s,
      bq s D = maxH D-s + ((children D).map fun oE => bq s oE.2).sum)
    (fuel : ℕ) (D : List Bool) (hD : IsDyck D) (hf : D.length < fuel) (s : ℕ) :
    speedMass s (gammaF fuel D) = bq s D := by
  induction fuel generalizing D with
  | zero => omega
  | succ fuel ih =>
    rw [gammaF_succ, speedMass_flatMap, bq_hills D hD s]
    congr 1
    apply List.map_congr_left
    intro oh ho
    have hh := hills_spec hD ho
    have hlen := hills_length_le ho
    rw [speedMass_shift, hframe oh.2 hh.1 hh.2 (hills_primitive hD ho)]
    change (⟨ups oh.2, dns oh.2⟩ : Gl).speed-s + speedMass s _ = _
    rw [speedMass_flatMap]
    congr 1
    · simp [Gl.speed, ups]
    refine congrArg List.sum (List.map_congr_left fun oE hE => ?_)
    rw [speedMass_shift]
    exact ih oE.2 (children_dyck oh.2 hh.1 hh.2 oE hE)
      (by have := children_short oh.2 hh.1 hh.2 oE hE; omega)
theorem speedMass_diff (s : ℕ) (gs : List Gl) :
    ((gs.filter fun g => decide (s < g.speed)).length) = speedMass s gs - speedMass (s+1) gs := by
  rw [speedMass, speedMass, ← sum_sub_eq gs (fun g => g.speed-s) (fun g => g.speed-(s+1))
    (by intro g hg; omega)]
  induction gs with
  | nil => simp
  | cons g gs ih => by_cases h : s < g.speed <;> simp [List.filter_cons, h, ih] <;> omega
theorem gamma_VW_of_hill_identity
    (hframe : ∀ (D : List Bool), IsDyck D → D ≠ [] →
      (∀ t, 0 < t → t < D.length → 0 < hAt D t) → ∀ s,
      bq s D = maxH D-s + ((children D).map fun oE => bq s oE.2).sum)
    (D : List Bool) (hD : IsDyck D) (s : ℕ) :
    ((gamma D).filter fun g => decide (s < g.speed)).length = bq s D - bq (s+1) D := by
  rw [speedMass_diff]
  exact congrArg₂ (·-·)
    (gammaF_mass_of_hill_identity hframe _ D hD (by simp) s)
    (gammaF_mass_of_hill_identity hframe _ D hD (by simp) (s+1))
end MMN.Glider
