import N8Run2

/-! N8 step: the recursion tree of `gamma`. A node is a (possibly complemented) Dyck factor of the
block; every glider is the root of a hill of a node, and conversely. -/

namespace MMN.N8Step

open KneserW MMN.Glider

theorem Gl.shift_shift (g : Gl) (a b : ℕ) : (g.shift a).shift b = g.shift (b + a) := by
  simp only [Gl.shift, List.map_map, Function.comp_def, Gl.mk.injEq]
  constructor <;> apply List.map_congr_left <;> intro x _ <;> ring

theorem Gl.shift_zero (g : Gl) : g.shift 0 = g := by
  simp [Gl.shift]

/-- Child words with their orientation: bits are complemented iff `fl'`, and the letter right
after the child is a `1` in the child's orientation. -/
def ChildOK (h : List Bool) (oE : ℕ × List Bool) (fl' : Bool) : Prop :=
  (∀ j < oE.2.length, oE.1 + j < h.length ∧
    oE.2.getD j false = xor fl' (h.getD (oE.1 + j) false)) ∧
  oE.1 + oE.2.length < h.length ∧ h.getD (oE.1 + oE.2.length) false = xor fl' true

inductive IsNode (D : List Bool) : ℕ → List Bool → Bool → Prop
  | root : IsNode D 0 D false
  | child {o : ℕ} {W : List Bool} {fl : Bool} {o' : ℕ} {h : List Bool}
      (oE : ℕ × List Bool) (fl' : Bool) :
      IsNode D o W fl → (o', h) ∈ hills W → oE ∈ children h → ChildOK h oE fl' →
      IsNode D (o + o' + oE.1) oE.2 (xor fl fl')

theorem seg_length_le (l : List Bool) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ l.length) :
    (seg l a b).length = b - a := by
  simp only [seg, List.length_take, List.length_drop]; omega

/-- Every child satisfies `ChildOK` for its orientation. -/
theorem childOK_of_mem (h : List Bool) (hh : IsDyck h) (hne : h ≠ []) (oE : ℕ × List Bool)
    (hE : oE ∈ children h) : ∃ fl', ChildOK h oE fl' := by
  have hH := maxH_pos hh hne
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at hE
  rcases hE with (⟨ab, hab, rfl⟩ | ⟨ab, hab, rfl⟩) | rfl
  · obtain ⟨a, b⟩ := ab
    obtain ⟨k, hk, hkH, rfl, rfl⟩ := up_pair hab
    have hs := lastUp_spec h hk (by omega : k ≤ maxH h)
    have hs' := lastUp_spec h (by omega : 1 ≤ k+1) hkH
    have ho := lastUp_order h hk hkH
    have hp := (peak_spec h).1
    refine ⟨false, fun j hj => by simpa using seg_getD h _ _ j hj, ?_, ?_⟩
    · rw [seg_length_le _ _ _ (by omega) (by omega)]; dsimp only; omega
    · rw [seg_length_le _ _ _ (by omega) (by omega)]; dsimp only
      rw [show lastUp h k + 1 + (lastUp h (k+1) - (lastUp h k + 1)) = lastUp h (k+1) by omega]
      simpa using hs'.2.1
  · obtain ⟨a, b⟩ := ab
    obtain ⟨k, hk, hkH, rfl, rfl⟩ := down_pair hab
    have hs := lastDown_spec h hh.1 hk (by omega : k ≤ maxH h)
    have hs' := lastDown_spec h hh.1 (by omega : 1 ≤ k+1) hkH
    have ho := lastDown_order h hh.1 hk hkH
    refine ⟨true, fun j hj => notseg_getD h _ _ j hj, ?_, ?_⟩
    · rw [List.length_map, seg_length_le _ _ _ (by omega) (by omega)]; dsimp only; omega
    · rw [List.length_map, seg_length_le _ _ _ (by omega) (by omega)]; dsimp only
      rw [show lastDown h (k+1) + 1 + (lastDown h k - (lastDown h (k+1) + 1)) = lastDown h k by
        omega]
      have := hs.2.2.1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.2.1,
        Option.getD_some] at this ⊢
      simp [this]
  · have hd : (dns h).headD 0 = lastDown h (maxH h) := down_head h hH
    have hs := lastDown_spec h hh.1 hH le_rfl
    refine ⟨true, fun j hj => notseg_getD h _ _ j hj, ?_, ?_⟩
    · rw [List.length_map, hd, seg_length_le _ _ _ hs.1 (by omega)]; dsimp only; omega
    · rw [List.length_map, hd, seg_length_le _ _ _ hs.1 (by omega)]; dsimp only
      rw [show peak h + (lastDown h (maxH h) - peak h) = lastDown h (maxH h) by omega]
      have := hs.2.2.1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.2.1,
        Option.getD_some] at this ⊢
      simp [this]

/-- Nodes are Dyck words sitting in `D` with the stated orientation. -/
theorem node_spec {D : List Bool} (hD : IsDyck D) {o : ℕ} {W : List Bool} {fl : Bool}
    (hn : IsNode D o W fl) : IsDyck W ∧ o + W.length ≤ D.length ∧
      ∀ j < W.length, D.getD (o + j) false = xor fl (W.getD j false) := by
  induction hn with
  | root => exact ⟨hD, by simp, fun j _ => by simp⟩
  | @child o W fl o' h oE fl' hn ho hE hok ih =>
    obtain ⟨hW, hlen, hbits⟩ := ih
    have hh := hills_spec hW ho
    have hl := hills_length_le ho
    refine ⟨children_dyck h hh.1 hh.2 oE hE, ?_, ?_⟩
    · have h1 := hok.2.1
      have h2 := hill_getD W ho _ h1
      omega
    · intro j hj
      obtain ⟨h1, h2⟩ := hok.1 j hj
      obtain ⟨h3, h4⟩ := hill_getD W ho _ h1
      rw [show o + o' + oE.1 + j = o + (o' + (oE.1 + j)) by omega, hbits _ h3, ← h4, h2]
      cases fl <;> cases fl' <;> simp

/-- The letter right after a child node is a `1` in the node's orientation. -/
theorem node_next {D : List Bool} (hD : IsDyck D) {o : ℕ} {W : List Bool} {fl : Bool}
    (hn : IsNode D o W fl) :
    (o = 0 ∧ W = D ∧ fl = false) ∨
      (o + W.length < D.length ∧ D.getD (o + W.length) false = xor fl true) := by
  cases hn with
  | root => exact Or.inl ⟨rfl, rfl, rfl⟩
  | @child o0 W0 fl0 o' h oE fl' hn ho hE hok =>
    right
    obtain ⟨hW, hlen, hbits⟩ := node_spec hD hn
    obtain ⟨h3, h4⟩ := hill_getD W0 ho _ hok.2.1
    refine ⟨by omega, ?_⟩
    rw [show o0 + o' + oE.1 + oE.2.length = o0 + (o' + (oE.1 + oE.2.length)) by omega,
      hbits _ h3, ← h4, hok.2.2]
    cases fl0 <;> cases fl' <;> simp

/-- Every glider of a node is the root of a hill of a (deeper or equal) node. -/
theorem glider_node_aux {D : List Bool} (hD : IsDyck D) (f : ℕ) : ∀ {o : ℕ} {W : List Bool}
    {fl : Bool}, IsNode D o W fl → ∀ g ∈ gammaF f W,
    ∃ o2 W2 fl2 o2' h2, IsNode D o2 W2 fl2 ∧ (o2', h2) ∈ hills W2 ∧
      g.shift o = (Gl.mk (ups h2) (dns h2)).shift (o2 + o2') := by
  induction f with
  | zero => intro o W fl _ g hg; simp [gammaF] at hg
  | succ f ih =>
    intro o W fl hn g hg
    obtain ⟨hW, -, -⟩ := node_spec hD hn
    rw [gammaF_succ] at hg
    obtain ⟨⟨o',h⟩, ho, hmap⟩ := List.mem_flatMap.mp hg
    obtain ⟨q, hcons, rfl⟩ := List.mem_map.mp hmap
    rcases List.mem_cons.mp hcons with rfl | hchild
    · exact ⟨o, W, fl, o', h, hn, ho, by rw [Gl.shift_shift]⟩
    · obtain ⟨oE, hE, hmap2⟩ := List.mem_flatMap.mp hchild
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmap2
      have hh := hills_spec hW ho
      obtain ⟨fl', hok⟩ := childOK_of_mem h hh.1 hh.2 oE hE
      have hn' := IsNode.child oE fl' hn ho hE hok
      obtain ⟨o2, W2, fl2, o2', h2, hn2, ho2, he⟩ := ih hn' r hr
      refine ⟨o2, W2, fl2, o2', h2, hn2, ho2, ?_⟩
      rw [Gl.shift_shift, Gl.shift_shift, ← he]

theorem glider_node {D : List Bool} (hD : IsDyck D) (g : Gl) (hg : g ∈ gamma D) :
    ∃ o W fl o' h, IsNode D o W fl ∧ (o', h) ∈ hills W ∧
      g = (Gl.mk (ups h) (dns h)).shift (o + o') := by
  obtain ⟨o2, W2, fl2, o2', h2, hn2, ho2, he⟩ := glider_node_aux hD _ IsNode.root g hg
  rw [Gl.shift_zero] at he
  exact ⟨o2, W2, fl2, o2', h2, hn2, ho2, he⟩

/-- Gliders of a node are gliders of `D`. -/
theorem node_gamma {D : List Bool} (hD : IsDyck D) {o : ℕ} {W : List Bool} {fl : Bool}
    (hn : IsNode D o W fl) : ∀ g ∈ gamma W, g.shift o ∈ gamma D := by
  induction hn with
  | root => intro g hg; rwa [Gl.shift_zero]
  | @child o W fl o' h oE fl' hn ho hE hok ih =>
    intro g hg
    obtain ⟨hW, -, -⟩ := node_spec hD hn
    have hh := hills_spec hW ho
    have hsh := children_short h hh.1 hh.2 oE hE
    have hl := hills_length_le ho
    unfold gamma at hg
    rw [gammaF_fuel _ W.length _ (children_dyck h hh.1 hh.2 oE hE) (by omega) (by omega)] at hg
    have hm := mem_gammaF_child ho hE hg
    have := ih _ hm
    rw [Gl.shift_shift, Gl.shift_shift] at this
    exact this

theorem node_glider {D : List Bool} (hD : IsDyck D) {o : ℕ} {W : List Bool} {fl : Bool}
    (hn : IsNode D o W fl) {o' : ℕ} {h : List Bool} (ho : (o', h) ∈ hills W) :
    (Gl.mk (ups h) (dns h)).shift (o + o') ∈ gamma D := by
  have := node_gamma hD hn _ (root_mem_gamma ho)
  rwa [Gl.shift_shift] at this

end MMN.N8Step
