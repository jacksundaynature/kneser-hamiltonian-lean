import MMNGliderAll

/-! With one common speed there are no recursive child gliders: every glider
is the root of an ordinary hill. In particular none is inverted. -/
namespace MMN.Glider
open KneserW

theorem seg_bit (D : List Bool) (o e j : ℕ) (hj : j < (seg D o e).length) :
    o+j < D.length ∧ (seg D o e).getD j false = D.getD (o+j) false := by
  have hh := hj
  simp only [seg, List.length_take, List.length_drop] at hh
  refine ⟨by omega,?_⟩
  simp only [seg, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by omega : j < e-o), List.getElem?_drop]

theorem hill_bit (D : List Bool) {o : ℕ} {h : List Bool}
    (ho : (o,h) ∈ hills D) (j : ℕ) (hj : j < h.length) :
    o+j < D.length ∧ h.getD j false = D.getD (o+j) false := by
  obtain ⟨⟨b,e⟩,hb,he⟩ := List.mem_map.mp ho
  rcases Prod.mk.inj he with ⟨rfl,rfl⟩
  exact seg_bit D b e j hj

theorem block_bit (D : List Bool) {o : ℕ} {h : List Bool}
    (ho : (o,h) ∈ blocks D) (j : ℕ) (hj : j < h.length) :
    o+j < D.length ∧ h.getD j false = D.getD (o+j) false := by
  obtain ⟨⟨b,e⟩,hb,he⟩ := List.mem_map.mp ho
  rcases Prod.mk.inj he with ⟨rfl,rfl⟩
  exact seg_bit D (b+1) e j hj

/-- A child has smaller speed than the root of its enclosing hill. -/
theorem gammaF_roots_of_uniform (fuel : ℕ) (D : List Bool) (hD : IsDyck D)
    (a : ℕ) (hall : ∀ g ∈ gammaF fuel D, g.speed = a)
    (g : Gl) (hg : g ∈ gammaF fuel D) :
    ∃ o h, (o,h) ∈ hills D ∧ g = (Gl.mk (ups h) (dns h)).shift o := by
  cases fuel with
  | zero => simp [gammaF] at hg
  | succ fuel =>
    have hga := hall g hg
    rw [gammaF_succ] at hg
    obtain ⟨⟨o,h⟩,ho,hmap⟩ := List.mem_flatMap.mp hg
    obtain ⟨q,hcons,rfl⟩ := List.mem_map.mp hmap
    rcases List.mem_cons.mp hcons with rfl | hchild
    · exact ⟨o,h,ho,rfl⟩
    · obtain ⟨oE,hE,hmap2⟩ := List.mem_flatMap.mp hchild
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hmap2
      have hh := hills_spec hD ho
      have hroot : (Gl.mk (ups h) (dns h)).shift o ∈ gammaF (fuel+1) D := by
        rw [gammaF_succ]
        exact List.mem_flatMap.mpr ⟨(o,h),ho,List.mem_map.mpr
          ⟨⟨ups h,dns h⟩,List.mem_cons_self,rfl⟩⟩
      have hs := hall _ hroot
      have hspeed := gammaF_speed_le fuel oE.2 (children_dyck h hh.1 hh.2 oE hE) r hr
      have hlt := children_maxH_lt h hh.1 hh.2 (hills_primitive hD ho) oE hE
      simp only [Gl.speed, Gl.shift, ups, List.length_map, List.length_range] at hs
      simp only [shift_speed] at hga
      change r.speed ≤ maxH oE.2 at hspeed
      omega

theorem root_bits (D : List Bool) (hD : IsDyck D) :
    (∀ p ∈ ups D, p < D.length ∧ D.getD p false = true) ∧
    (∀ p ∈ dns D, p < D.length ∧ D.getD p false = false) := by
  constructor
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hj' := List.mem_range.mp hj
    have hs := lastUp_spec D (by omega : 1 ≤ j+1) (by omega)
    exact ⟨hs.1.trans_le (peak_spec D).1,hs.2.1⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hj' := List.mem_range.mp (List.mem_reverse.mp hj)
    have hs := lastDown_spec D hD.1 (by omega : 1 ≤ j+1) (by omega)
    exact ⟨hs.2.1,by simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hs.2.1, Option.getD_some] using hs.2.2.1⟩

theorem gamma_uniform_bits (D : List Bool) (hD : IsDyck D)
    (a : ℕ) (hall : ∀ g ∈ gamma D, g.speed = a) (g : Gl) (hg : g ∈ gamma D) :
    (∀ p ∈ g.A, D.getD p false = true) ∧
    (∀ p ∈ g.B, D.getD p false = false) := by
  obtain ⟨o,h,ho,rfl⟩ := gammaF_roots_of_uniform _ D hD a hall g hg
  have hs := root_bits h (hills_spec hD ho).1
  constructor
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact (hill_bit D ho j (hs.1 j hj).1).2.symm.trans (hs.1 j hj).2
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact (hill_bit D ho j (hs.2 j hj).1).2.symm.trans (hs.2 j hj).2

#print axioms seg_bit
#print axioms hill_bit
#print axioms block_bit
#print axioms gammaF_roots_of_uniform
#print axioms root_bits
#print axioms gamma_uniform_bits
end MMN.Glider
