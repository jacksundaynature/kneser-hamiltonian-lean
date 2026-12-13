import MMNGliderSpeed
import MMNGliderPartition
import MMNGliderBlocks
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
def Clean (g : Gl) : Prop := ∃ st : ℕ,
  g.A = (List.range g.speed).map (st+·) ∧
  g.B = (List.range g.speed).map (fun j => st+(g.speed+j))
theorem clean_shift {g : Gl} (hg : Clean g) (o : ℕ) : Clean (g.shift o) := by
  unfold Clean
  rw [shift_speed]
  obtain ⟨st,ha,hb⟩ := hg
  refine ⟨o+st, ?_, ?_⟩ <;>
    simp only [Gl.shift, ha, hb, List.map_map, Function.comp_def, Nat.add_assoc]
theorem root_clean (D : List Bool) (hD : IsDyck D) (hne : D ≠ [])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t)
    (hempty : ∀ oE ∈ children D, oE.2 = []) : Clean ⟨ups D,dns D⟩ := by
  have hgaps : (children D).flatMap (fun oE => List.range' oE.1 oE.2.length) = [] :=
    List.flatMap_eq_nil_iff.2 fun oE hE => by simp [hempty oE hE]
  have hp := hill_frame_partition D hD hne hpr
  rw [hgaps, List.append_nil] at hp
  have he : ups D ++ dns D = List.range D.length :=
    hp.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => Nat.le_antisymm)
      ((roots_pairwise D hD.1).imp Nat.le_of_lt) List.pairwise_le_range
  have hla : (ups D).length = maxH D := by simp [ups]
  have hlen := congrArg List.length he
  simp [hla, dns] at hlen
  have hb := congrArg (List.drop (maxH D)) he
  rw [← hla, List.drop_left, hla, List.range_eq_range', List.drop_range'] at hb
  refine ⟨0, ?_, ?_⟩ <;> simp only [Gl.speed, hla]
  · simpa [List.take_append, hla, List.take_range, Nat.min_eq_left (by omega : maxH D ≤ D.length)]
      using congrArg (List.take (maxH D)) he
  · simpa [show D.length-maxH D = maxH D by omega, List.range'_eq_map_range] using hb
theorem mem_gammaF_child {fuel : ℕ} {D : List Bool} {o : ℕ} {h : List Bool}
    (ho : (o,h) ∈ hills D) {oE : ℕ × List Bool} (hE : oE ∈ children h)
    {q : Gl} (hq : q ∈ gammaF fuel oE.2) :
    (q.shift oE.1).shift o ∈ gammaF (fuel+1) D := by
  rw [gammaF_succ]
  exact List.mem_flatMap.2 ⟨(o,h), ho, List.mem_map.2 ⟨q.shift oE.1, List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨oE, hE, List.mem_map.2 ⟨q, hq, rfl⟩⟩), rfl⟩⟩
theorem gammaF_min_clean (fuel : ℕ) (D : List Bool) (hD : IsDyck D) (hf : D.length < fuel)
    (g : Gl) (hg : g ∈ gammaF fuel D)
    (hmin : ∀ q ∈ gammaF fuel D, g.speed ≤ q.speed) : Clean g := by
  induction fuel generalizing D g with
  | zero => omega
  | succ fuel ih =>
    rw [gammaF_succ] at hg
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons] at hg
    obtain ⟨⟨o,h⟩,ho,q,hq,rfl⟩ := hg
    have hh := hills_spec hD ho
    have hpr := hills_primitive hD ho
    have hlen := hills_length_le ho
    rcases hq with rfl | ⟨oE,hE,r,hr,rfl⟩
    · refine clean_shift (root_clean h hh.1 hh.2 hpr fun oE hE => ?_) _
      by_contra hne
      have hdy := children_dyck h hh.1 hh.2 oE hE
      have := children_short h hh.1 hh.2 oE hE
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil (gammaF fuel oE.2) fun hz => hne <| by
        simpa [hz, positions] using (gammaF_partition fuel oE.2 hdy (by omega)).length_eq.symm
      have hm := hmin _ (mem_gammaF_child ho hE hr)
      have hs := gammaF_speed_le fuel oE.2 hdy r hr
      have := children_maxH_lt h hh.1 hh.2 hpr oE hE
      simp [Gl.speed, ups] at hm hs; omega
    · exact clean_shift (clean_shift (ih _ (children_dyck h hh.1 hh.2 oE hE)
        (by have := children_short h hh.1 hh.2 oE hE; omega) r hr fun q hq => by
          simpa using hmin _ (mem_gammaF_child ho hE hq)) _) _
private theorem fold_min_spec (xs : List ℕ) (hp : ∀ a ∈ xs, 0 < a) :
    ∀ a ∈ xs, 0 < xs.foldr (fun a b => if b=0 then a else min a b) 0 ∧
      xs.foldr (fun a b => if b=0 then a else min a b) 0 ≤ a := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro b hb
    have ha := hp a (by simp)
    have ih := ih fun c hc => hp c (by simp [hc])
    rw [List.foldr_cons]
    rcases List.mem_cons.1 hb with rfl | hb
    · split_ifs <;> omega
    · have := ih b hb; split_ifs <;> omega
theorem vmin_le {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n)
    (g : GlV n) (hg : g ∈ gliders x) : vmin x ≤ g.speed :=
  (fold_min_spec _ (fun a ha => by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.1 ha; exact (gliders_wf x hx q hq).2) _
    (List.mem_map.2 ⟨g,hg,rfl⟩)).2
theorem gliders_clean {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (g : GlV n) (hg : g ∈ gliders x) (hmin : g.speed = vmin x) :
    ∃ st : Fin n, g.A = (List.range g.speed).map (fun j => st + (j : Fin n)) ∧
      g.B = (List.range g.speed).map (fun j => st + ((g.speed + j : ℕ) : Fin n)) := by
  classical
  simp only [gliders, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨oD,hoD,q,hq,rfl⟩ := hg
  have hm : ∀ r ∈ gamma oD.2, q.speed ≤ r.speed := fun r hr => by
    simpa [← hmin, GlV.speed, Gl.speed] using
      vmin_le x hx _ (List.mem_flatMap.2 ⟨oD,hoD,List.mem_map.2 ⟨r,hr,rfl⟩⟩)
  obtain ⟨st,ha,hb⟩ := gammaF_min_clean (oD.2.length+1) _ (cut_blocks_dyck x hx oD hoD) (by omega) q hq hm
  refine ⟨cut0 x + ((oD.1+st : ℕ) : Fin n), ?_, ?_⟩ <;>
    simp [GlV.speed, ha, hb, List.map_map, Nat.cast_add, add_assoc] <;>
    simp only [← List.map_eq_flatMap, List.map_map, Function.comp_def, Nat.cast_add]
end MMN.Glider
