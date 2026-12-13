import N8BaseMountain
import MMNSlowStatic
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
theorem child_cases {h : List Bool} (hh : IsDyck h) (hH : 0 < maxH h) {oE : ℕ × List Bool}
    (hE : oE ∈ children h) :
    (∃ k, 1 ≤ k ∧ k+1 ≤ maxH h ∧ oE = (lastUp h k + 1, seg h (lastUp h k + 1) (lastUp h (k+1)))) ∨
    ∃ k s, 1 ≤ k ∧ k ≤ maxH h ∧ peak h ≤ s ∧ s ≤ lastDown h k ∧
      oE = (s, (seg h s (lastDown h k)).map not) := by
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at hE
  rcases hE with (⟨⟨a, b⟩, hab, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩) | rfl
  · obtain ⟨k, hk, hkH, rfl, rfl⟩ := up_pair hab
    exact .inl ⟨k, hk, hkH, rfl⟩
  · obtain ⟨k, hk, hkH, rfl, rfl⟩ := down_pair hab
    have := lastDown_order h hh.1 hk hkH
    have := (lastDown_spec h hh.1 (by omega : 1 ≤ k+1) hkH).1
    exact .inr ⟨k, _, hk, by omega, by omega, by omega, rfl⟩
  · exact .inr ⟨maxH h, peak h, hH, le_rfl, le_rfl, (lastDown_spec h hh.1 hH le_rfl).1, by
      rw [show (dns h).headD 0 = lastDown h (maxH h) from down_head h hH]⟩
def ChildOK (h : List Bool) (oE : ℕ × List Bool) (fl' : Bool) : Prop :=
  (∀ j < oE.2.length, oE.1 + j < h.length ∧
    oE.2.getD j false = xor fl' (h.getD (oE.1 + j) false)) ∧
  oE.1 + oE.2.length < h.length ∧ h.getD (oE.1 + oE.2.length) false = xor fl' true
theorem childOK_of_mem (h : List Bool) (hh : IsDyck h) (hne : h ≠ []) (oE : ℕ × List Bool)
    (hE : oE ∈ children h) : ∃ fl', ChildOK h oE fl' := by
  have hp := (peak_spec h).1
  rcases child_cases hh (maxH_pos hh hne) hE with ⟨k, hk, hkH, rfl⟩ | ⟨k, s, hk, hkH, hps, hsB, rfl⟩
  · have hs' := lastUp_spec h (by omega : 1 ≤ k+1) hkH
    have := lastUp_order h hk hkH
    refine ⟨false, fun j hj => by simpa using seg_getD h _ _ j hj, ?_⟩
    dsimp only
    rw [MMN.N8Copy.length_seg' _ (by omega),
      show lastUp h k + 1 + (lastUp h (k+1) - (lastUp h k + 1)) = lastUp h (k+1) by omega]
    exact ⟨by omega, by simpa using hs'.2.1⟩
  · have hs := lastDown_spec h hh.1 hk hkH
    refine ⟨true, fun j hj => notseg_getD h _ _ j hj, ?_⟩
    dsimp only
    rw [List.length_map, MMN.N8Copy.length_seg' _ hs.2.1.le,
      show s + (lastDown h k - s) = lastDown h k by omega]
    refine ⟨hs.2.1, ?_⟩
    have := hs.2.2.1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.2.1,
      Option.getD_some] at this ⊢
    simp [this]
theorem bits_map {h D : List Bool} {o : ℕ} {fl c : Bool}
    (hf : ∀ j < h.length, o+j < D.length ∧ h.getD j false = xor fl (D.getD (o+j) false))
    {L : List ℕ} (hL : ∀ p ∈ L, p < h.length ∧ h.getD p false = c) {d : Bool} (hd : xor fl c = d) :
    ∀ p ∈ L.map (o+·), p < D.length ∧ D.getD p false = d := by
  simp only [List.mem_map]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨h1, h2⟩ := hL p hp
  obtain ⟨h3, h4⟩ := hf p h1
  exact ⟨h3, by rw [← hd, ← h2, h4]; cases fl <;> simp⟩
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
    obtain ⟨b, hA, hB⟩ : ∃ b : Bool, (∀ p ∈ q.A, p < h.length ∧ h.getD p false = b) ∧
        (∀ p ∈ q.B, p < h.length ∧ h.getD p false = !b) := by
      rcases List.mem_cons.mp hcons with rfl | hchild
      · exact ⟨true, root_bits h hh.1⟩
      · obtain ⟨oE,hE,hmap2⟩ := List.mem_flatMap.mp hchild
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hmap2
        obtain ⟨b', hA', hB'⟩ := ih oE.2 (children_dyck h hh.1 hh.2 oE hE) r hr
        obtain ⟨fl, hfl, -⟩ := childOK_of_mem h hh.1 hh.2 oE hE
        exact ⟨xor fl b', bits_map hfl hA' rfl, bits_map hfl hB' (by cases fl <;> cases b' <;> rfl)⟩
    have hf : ∀ j < h.length, o+j < D.length ∧ h.getD j false = xor false (D.getD (o+j) false) :=
      by simpa using hill_getD D ho
    exact ⟨b, bits_map hf hA (by cases b <;> rfl), bits_map hf hB (by cases b <;> rfl)⟩
variable {n : ℕ} [NeZero n]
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
  exact ⟨b, fun p hp => by
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    rw [key p' (hA p' hp').1, (hA p' hp').2], fun p hp => by
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    rw [key p' (hB p' hp').1, (hB p' hp').2]⟩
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
  cases b <;> [right; left] <;> exact ⟨by simpa using h0, fun j hj => by simpa using hA' j hj,
    fun j hj => by simpa using hB' j hj⟩
end MMN.N8Step
