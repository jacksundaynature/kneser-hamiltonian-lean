import N8BaseMountain

/-! N8 step: every glider reads one bit on its `A`-steps and the opposite bit on its `B`-steps. -/

namespace MMN.N8Step

open KneserW KneserFactor MMN.Glider Fin.CommRing

theorem seg_getD (D : List Bool) (o e j : ℕ) (hj : j < (seg D o e).length) :
    o+j < D.length ∧ (seg D o e).getD j false = D.getD (o+j) false := by
  have hh := hj
  simp only [seg, List.length_take, List.length_drop] at hh
  refine ⟨by omega,?_⟩
  simp only [seg, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by omega : j < e-o), List.getElem?_drop]

theorem hill_getD (D : List Bool) {o : ℕ} {h : List Bool}
    (ho : (o,h) ∈ hills D) (j : ℕ) (hj : j < h.length) :
    o+j < D.length ∧ h.getD j false = D.getD (o+j) false := by
  obtain ⟨⟨b,e⟩,hb,he⟩ := List.mem_map.mp ho
  rcases Prod.mk.inj he with ⟨rfl,rfl⟩
  exact seg_getD D b e j hj

theorem block_getD (D : List Bool) {o : ℕ} {h : List Bool}
    (ho : (o,h) ∈ blocks D) (j : ℕ) (hj : j < h.length) :
    o+j < D.length ∧ h.getD j false = D.getD (o+j) false := by
  obtain ⟨⟨b,e⟩,hb,he⟩ := List.mem_map.mp ho
  rcases Prod.mk.inj he with ⟨rfl,rfl⟩
  exact seg_getD D (b+1) e j hj

theorem notseg_getD (D : List Bool) (o e j : ℕ) (hj : j < ((seg D o e).map not).length) :
    o+j < D.length ∧ ((seg D o e).map not).getD j false = xor true (D.getD (o+j) false) := by
  rw [List.length_map] at hj
  obtain ⟨h1, h2⟩ := seg_getD D o e j hj
  refine ⟨h1, ?_⟩
  rw [← h2]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem child_getD (h : List Bool) (oE : ℕ × List Bool) (hE : oE ∈ children h) :
    ∃ fl : Bool, ∀ j < oE.2.length,
      oE.1 + j < h.length ∧ oE.2.getD j false = xor fl (h.getD (oE.1 + j) false) := by
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at hE
  rcases hE with (⟨ab, -, rfl⟩ | ⟨ab, -, rfl⟩) | rfl
  · exact ⟨false, fun j hj => by simpa using seg_getD h _ _ j hj⟩
  · exact ⟨true, fun j hj => notseg_getD h _ _ j hj⟩
  · exact ⟨true, fun j hj => notseg_getD h _ _ j hj⟩

theorem root_getD (D : List Bool) (hD : IsDyck D) :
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

/-- Every glider of a Dyck word reads one bit on `A` and the other bit on `B`. -/
theorem gammaF_bits (fuel : ℕ) : ∀ (D : List Bool), IsDyck D → ∀ g ∈ gammaF fuel D,
    ∃ b : Bool, (∀ p ∈ g.A, p < D.length ∧ D.getD p false = b) ∧
      (∀ p ∈ g.B, p < D.length ∧ D.getD p false = !b) := by
  induction fuel with
  | zero => intro D _ g hg; simp [gammaF] at hg
  | succ fuel ih =>
    intro D hD g hg
    rw [gammaF_succ] at hg
    obtain ⟨⟨o,h⟩,ho,hmap⟩ := List.mem_flatMap.mp hg
    obtain ⟨q,hcons,rfl⟩ := List.mem_map.mp hmap
    have hh := hills_spec hD ho
    -- bits of `q` inside `h`
    obtain ⟨b, hA, hB⟩ : ∃ b : Bool, (∀ p ∈ q.A, p < h.length ∧ h.getD p false = b) ∧
        (∀ p ∈ q.B, p < h.length ∧ h.getD p false = !b) := by
      rcases List.mem_cons.mp hcons with rfl | hchild
      · exact ⟨true, (root_getD h hh.1).1, (root_getD h hh.1).2⟩
      · obtain ⟨oE,hE,hmap2⟩ := List.mem_flatMap.mp hchild
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hmap2
        obtain ⟨b', hA', hB'⟩ := ih oE.2 (children_dyck h hh.1 hh.2 oE hE) r hr
        obtain ⟨fl, hfl⟩ := child_getD h oE hE
        refine ⟨xor fl b', ?_, ?_⟩
        · intro p hp
          obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
          obtain ⟨h1, h2⟩ := hA' p' hp'
          obtain ⟨h3, h4⟩ := hfl p' h1
          refine ⟨h3, ?_⟩
          rw [← h2, h4]; cases fl <;> simp
        · intro p hp
          obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
          obtain ⟨h1, h2⟩ := hB' p' hp'
          obtain ⟨h3, h4⟩ := hfl p' h1
          refine ⟨h3, ?_⟩
          rw [h4] at h2
          cases fl <;> cases b' <;> simp_all
    refine ⟨b, ?_, ?_⟩
    · intro p hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2⟩ := hA p' hp'
      obtain ⟨h3, h4⟩ := hill_getD D ho p' h1
      exact ⟨h3, h4 ▸ h2⟩
    · intro p hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2⟩ := hB p' hp'
      obtain ⟨h3, h4⟩ := hill_getD D ho p' h1
      exact ⟨h3, h4 ▸ h2⟩

variable {n : ℕ} [NeZero n]

/-- Vertex level: a glider of `x` is uniformly oriented. -/
theorem glider_bits (x : Finset (Fin n)) (hx : 2 * x.card < n) (g : GlV n) (hg : g ∈ gliders x) :
    ∃ b : Bool, (∀ p ∈ g.A, decide (p ∈ x) = b) ∧ (∀ p ∈ g.B, decide (p ∈ x) = !b) := by
  classical
  obtain ⟨oD, hoD, hmap⟩ := List.mem_flatMap.mp hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hmap
  have hDy := cut_blocks_dyck x hx oD hoD
  obtain ⟨b, hA, hB⟩ := gammaF_bits _ oD.2 hDy g0 hg0
  have hlen : ((word x).rotate (cut0 x).val).length = n := by simp [word]
  have key : ∀ p, p < oD.2.length → decide (cut0 x + ((oD.1 + p : ℕ) : Fin n) ∈ x) =
      oD.2.getD p false := by
    intro p hp
    obtain ⟨h1, h2⟩ := block_getD _ hoD p hp
    rw [h2, word_rotate_getD x _ _ (by omega)]
  refine ⟨b, ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    rw [key p' (hA p' hp').1, (hA p' hp').2]
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    rw [key p' (hB p' hp').1, (hB p' hp').2]

/-- The bits of a block glider: `1^a 0^a` or `0^a 1^a`. -/
theorem SlowBlock.bits {x : Finset (Fin n)} {a : ℕ} {st : Fin n} (hx : 2 * x.card < n)
    (hs : SlowBlock x a st) (ha : 0 < a) :
    (st ∈ x ∧ (∀ j < a, st + (j : Fin n) ∈ x) ∧ ∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ x) ∨
    (st ∉ x ∧ (∀ j < a, st + (j : Fin n) ∉ x) ∧ ∀ j < a, st + ((a + j : ℕ) : Fin n) ∈ x) := by
  classical
  obtain ⟨g, hg, -, hA, hB⟩ := hs
  obtain ⟨b, hbA, hbB⟩ := glider_bits x hx g hg
  have hA' : ∀ j < a, decide (st + (j : Fin n) ∈ x) = b := fun j hj =>
    hbA _ (by rw [hA]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have hB' : ∀ j < a, decide (st + ((a + j : ℕ) : Fin n) ∈ x) = !b := fun j hj =>
    hbB _ (by rw [hB]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have h0 := hA' 0 ha
  simp only [Nat.cast_zero, add_zero] at h0
  cases b
  · right
    refine ⟨by simpa using h0, fun j hj => by simpa using hA' j hj, fun j hj => by
      simpa using hB' j hj⟩
  · left
    refine ⟨by simpa using h0, fun j hj => by simpa using hA' j hj, fun j hj => by
      simpa using hB' j hj⟩

/-- Every position of a glider is in a block: a one or a matched zero. -/
theorem SlowBlock.matched' {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hx : 2 * x.card < n) (j : ℕ) (hj : j < 2 * a) :
    st + (j : Fin n) ∈ x ∨ st + (j : Fin n) ∈ fac x := by
  obtain ⟨g,hg,_,hA,hB⟩ := hs
  apply (gliders_partition x hx).2 _ |>.mp
  apply List.mem_flatMap.mpr
  refine ⟨g,hg,?_⟩
  by_cases hja : j < a
  · apply List.mem_append_left
    rw [hA]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr hja,rfl⟩
  · apply List.mem_append_right
    rw [hB]
    refine List.mem_map.mpr ⟨j-a,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_cancel' (by omega : a ≤ j)]

end MMN.N8Step
