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
  have hgaps : (children D).flatMap (fun oE => List.range' oE.1 oE.2.length) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro oE hE
    rw [hempty oE hE]
    simp
  have hp := hill_frame_partition D hD hne hpr
  rw [hgaps, List.append_nil] at hp
  have he : ups D ++ dns D = List.range D.length :=
    List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ hab hba => Nat.le_antisymm hab hba)
      ((roots_pairwise D hD.1).imp Nat.le_of_lt) List.pairwise_le_range hp
  have hlen := congrArg List.length he
  simp only [List.length_append, ups, dns, List.length_map, List.length_reverse,
    List.length_range] at hlen
  have ha := congrArg (List.take (maxH D)) he
  have hb := congrArg (List.drop (maxH D)) he
  have hla : (ups D).length = maxH D := by simp [ups]
  have hlb : (dns D).length = maxH D := by simp [dns]
  have ha' : ups D = List.range (maxH D) := by
    simpa [List.take_append, hla, List.take_range, Nat.min_eq_left (by omega : maxH D ≤ D.length)] using ha
  have hb' : dns D = (List.range (maxH D)).map (maxH D+·) := by
    rw [← hla, List.drop_left] at hb
    rw [hla, List.range_eq_range', List.drop_range'] at hb
    simpa [show D.length-maxH D = maxH D by omega, List.range'_eq_map_range] using hb
  refine ⟨0, ?_, ?_⟩
  · simpa [Gl.speed, hla] using ha'
  · simpa [Gl.speed, hla] using hb'

theorem mem_gammaF_child {fuel : ℕ} {D : List Bool} {o : ℕ} {h : List Bool}
    (ho : (o,h) ∈ hills D) {oE : ℕ × List Bool} (hE : oE ∈ children h)
    {q : Gl} (hq : q ∈ gammaF fuel oE.2) :
    (q.shift oE.1).shift o ∈ gammaF (fuel+1) D := by
  rw [gammaF_succ]
  apply List.mem_flatMap.mpr
  refine ⟨(o,h),ho,List.mem_map.mpr ⟨q.shift oE.1,?_,rfl⟩⟩
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨oE,hE,List.mem_map.mpr ⟨q,hq,rfl⟩⟩

/-- A minimum-speed glider has no gaps in its two consecutive runs. -/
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
    rcases hq with rfl | hq
    · apply clean_shift
      apply root_clean h hh.1 hh.2 hpr
      intro oE hE
      by_contra hne
      have hdy := children_dyck h hh.1 hh.2 oE hE
      have hshort := children_short h hh.1 hh.2 oE hE
      have hfu : oE.2.length < fuel := by omega
      have hnonempty : gammaF fuel oE.2 ≠ [] := by
        intro hz
        have hp := gammaF_partition fuel oE.2 hdy hfu
        rw [hz] at hp
        have hl := hp.length_eq
        simp [positions] at hl
        exact hne ((by simpa using hl.symm))
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ hnonempty
      have hm := hmin _ (mem_gammaF_child ho hE hr)
      simp only [shift_speed] at hm
      simp only [Gl.speed, ups, List.length_map, List.length_range] at hm
      have hspeed := gammaF_speed_le fuel oE.2 hdy r hr
      have hlt := children_maxH_lt h hh.1 hh.2 hpr oE hE
      change r.A.length ≤ maxH oE.2 at hspeed
      omega
    · obtain ⟨oE,hE,r,hr,rfl⟩ := hq
      apply clean_shift
      apply clean_shift
      apply ih _ (children_dyck h hh.1 hh.2 oE hE)
        (by have := children_short h hh.1 hh.2 oE hE; omega) r hr
      intro q hq
      simpa only [shift_speed] using hmin _ (mem_gammaF_child ho hE hq)

theorem gamma_min_clean (D : List Bool) (hD : IsDyck D) (g : Gl) (hg : g ∈ gamma D)
    (hmin : ∀ q ∈ gamma D, g.speed ≤ q.speed) : Clean g :=
  gammaF_min_clean _ D hD (by omega) g hg hmin

private theorem fold_min_spec (xs : List ℕ) (hp : ∀ a ∈ xs, 0 < a) :
    (xs = [] ∧ xs.foldr (fun a b => if b=0 then a else min a b) 0 = 0) ∨
    (0 < xs.foldr (fun a b => if b=0 then a else min a b) 0 ∧
      ∀ a ∈ xs, xs.foldr (fun a b => if b=0 then a else min a b) 0 ≤ a) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hp a (by simp)
    have ht : ∀ b ∈ xs, 0 < b := fun b hb => hp b (by simp [hb])
    rcases ih ht with ⟨rfl,hz⟩ | ⟨hpos,hle⟩
    · right; simp [ha]
    · right
      rw [List.foldr_cons, if_neg (by omega)]
      refine ⟨by omega, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.min_le_left _ _
      · exact (Nat.min_le_right _ _).trans (hle b hb)

theorem vmin_le {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n)
    (g : GlV n) (hg : g ∈ gliders x) : vmin x ≤ g.speed := by
  have hp : ∀ a ∈ (gliders x).map GlV.speed, 0 < a := by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    exact (gliders_wf x hx q hq).2
  have hm : g.speed ∈ (gliders x).map GlV.speed := List.mem_map.mpr ⟨g,hg,rfl⟩
  rcases fold_min_spec _ hp with ⟨hz,_⟩ | ⟨_,hle⟩
  · rw [hz] at hm; contradiction
  · exact hle _ hm

/-- T7.6: the statement from the work order, unchanged. -/
theorem gliders_clean {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (g : GlV n) (hg : g ∈ gliders x) (hmin : g.speed = vmin x) :
    ∃ st : Fin n, g.A = (List.range g.speed).map (fun j => st + (j : Fin n)) ∧
      g.B = (List.range g.speed).map (fun j => st + ((g.speed + j : ℕ) : Fin n)) := by
  classical
  simp only [gliders, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨oD,hoD,q,hq,rfl⟩ := hg
  have hm : ∀ r ∈ gamma oD.2, q.speed ≤ r.speed := by
    intro r hr
    have hmem : (⟨r.A.map (fun a => cut0 x + ((oD.1+a : ℕ) : Fin n)),
      r.B.map (fun b => cut0 x + ((oD.1+b : ℕ) : Fin n))⟩ : GlV n) ∈ gliders x := by
      exact List.mem_flatMap.mpr ⟨oD,hoD,List.mem_map.mpr ⟨r,hr,rfl⟩⟩
    have hh := vmin_le x hx _ hmem
    rw [← hmin] at hh
    simpa only [GlV.speed, Gl.speed, List.length_map] using hh
  obtain ⟨st,ha,hb⟩ := gamma_min_clean oD.2 (cut_blocks_dyck x hx oD hoD) q hq hm
  refine ⟨cut0 x + ((oD.1+st : ℕ) : Fin n), ?_, ?_⟩ <;>
    simp [GlV.speed, ha, hb, List.map_map, Nat.cast_add, add_assoc] <;>
    simp only [← List.map_eq_flatMap, List.map_map, Function.comp_def, Nat.cast_add]

#print axioms gamma_min_clean
#print axioms gliders_clean

end MMN.Glider
