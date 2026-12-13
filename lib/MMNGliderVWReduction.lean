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
    (((a::xs).zip xs).map fun ab => seg D ab.1 ab.2).flatten = seg D a b := by
  induction xs generalizing a with
  | nil =>
    have hab : a=b := by simpa using he
    simp [seg,hab]
  | cons c xs ih =>
    have hsc := List.pairwise_cons.mp hs
    have hac : a ≤ c := hsc.1 c (by simp)
    have he' : (c::xs).getLast? = some b := by simpa using he
    have hcb : c ≤ b := by
      have hm := List.mem_of_getLast? he'
      rcases List.mem_cons.mp hm with rfl | hm
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsc.2).1 b hm
    simp only [List.zip_cons_cons, List.map_cons, List.flatten_cons]
    rw [ih c hsc.2 he', seg_append D hac hcb]

theorem hills_flatten (D : List Bool) (hD : IsDyck D) :
    ((hills D).map Prod.snd).flatten = D := by
  let zs := (List.range (D.length+1)).filter fun t => decide (hAt D t = 0)
  have hh : zs.head? = some 0 := by
    dsimp [zs]
    rw [List.range_eq_range', List.range'_succ]
    simp
  have hl : zs.getLast? = some D.length := by
    dsimp [zs]
    rw [List.range_succ, List.filter_append]
    simp [hAt_length,hD.1]
  obtain ⟨xs,hxs⟩ := List.head?_eq_some_iff.mp hh
  have he := adjacent_segs D xs 0 D.length
    (by rw [← hxs]; exact List.pairwise_le_range.filter _) (by rw [← hxs]; exact hl)
  change (((zs.zip zs.tail).map (fun ab => (ab.1,seg D ab.1 ab.2))).map Prod.snd).flatten = D
  rw [List.map_map, hxs]
  simpa only [List.tail_cons, Function.comp_def, seg, Nat.sub_zero, List.drop_zero,
    List.take_length] using he

theorem dyck_flatten (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) :
    IsDyck Ds.flatten := by
  induction Ds with
  | nil => simp [IsDyck]
  | cons D Ds ih =>
    exact dyck_append (hD D (by simp)) (ih (fun E hE => hD E (by simp [hE])))

theorem bq_flatten (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (s : ℕ) :
    bq s Ds.flatten = (Ds.map (bq s)).sum := by
  induction Ds with
  | nil => simp [bq, iterate_r10_nil]
  | cons D Ds ih =>
    have ht : ∀ E ∈ Ds, IsDyck E := fun E hE => hD E (by simp [hE])
    simp only [List.flatten_cons, List.map_cons, List.sum_cons]
    rw [bq_append (hD D (by simp)) (dyck_flatten Ds ht), ih ht]

theorem bq_hills (D : List Bool) (hD : IsDyck D) (s : ℕ) :
    bq s D = ((hills D).map fun oh => bq s oh.2).sum := by
  have hd : ∀ E ∈ (hills D).map Prod.snd, IsDyck E := by
    intro E hE
    obtain ⟨oh,ho,rfl⟩ := List.mem_map.mp hE
    exact (hills_spec hD ho).1
  have hh := bq_flatten ((hills D).map Prod.snd) hd s
  rw [hills_flatten D hD, List.map_map] at hh
  exact hh

/-- Weighted speed mass after `s` deletion rounds. -/
def speedMass (s : ℕ) (gs : List Gl) : ℕ := (gs.map fun g => g.speed-s).sum

theorem speedMass_shift (s o : ℕ) (gs : List Gl) :
    speedMass s (gs.map (Gl.shift o)) = speedMass s gs := by
  simp [speedMass, List.map_map, Function.comp_def]

theorem speedMass_flatMap {α : Type*} (s : ℕ) (xs : List α) (f : α → List Gl) :
    speedMass s (xs.flatMap f) = (xs.map fun x => speedMass s (f x)).sum := by
  induction xs with
  | nil => simp [speedMass]
  | cons a xs ih => simpa [speedMass, List.map_append, List.sum_append] using congrArg ((speedMass s (f a)) + ·) ih

/-- A sufficient local identity for VW. The hypothesis concerns one primitive hill only. -/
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
    have hroot : (⟨ups oh.2, dns oh.2⟩ : Gl).speed = maxH oh.2 := by simp [Gl.speed, ups]
    change (⟨ups oh.2, dns oh.2⟩ : Gl).speed-s + speedMass s _ = _
    rw [hroot]
    rw [speedMass_flatMap]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro oE hE
    rw [speedMass_shift]
    exact ih oE.2 (children_dyck oh.2 hh.1 hh.2 oE hE)
      (by have := children_short oh.2 hh.1 hh.2 oE hE; omega)

theorem speedMass_diff (s : ℕ) (gs : List Gl) :
    ((gs.filter fun g => decide (s < g.speed)).length) = speedMass s gs - speedMass (s+1) gs := by
  rw [speedMass, speedMass, ← sum_sub_eq gs (fun g => g.speed-s) (fun g => g.speed-(s+1))
    (by intro g hg; omega)]
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : s < g.speed
    · simp only [h, decide_true, ↓reduceIte, List.length_cons]
      rw [ih]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      omega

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

#print axioms gamma_VW_of_hill_identity
end MMN.Glider
