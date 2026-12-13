import N8Run2
namespace MMN.N8Step
open KneserW MMN.Glider
theorem Gl.shift_shift (g : Gl) (a b : ℕ) : (g.shift a).shift b = g.shift (b + a) := by
  simp only [Gl.shift, List.map_map, Function.comp_def, Gl.mk.injEq]
  constructor <;> apply List.map_congr_left <;> intro x _ <;> ring
inductive IsNode (D : List Bool) : ℕ → List Bool → Bool → Prop
  | root : IsNode D 0 D false
  | child {o : ℕ} {W : List Bool} {fl : Bool} {o' : ℕ} {h : List Bool}
      (oE : ℕ × List Bool) (fl' : Bool) :
      IsNode D o W fl → (o', h) ∈ hills W → oE ∈ children h → ChildOK h oE fl' →
      IsNode D (o + o' + oE.1) oE.2 (xor fl fl')
theorem node_spec {D : List Bool} (hD : IsDyck D) {o : ℕ} {W : List Bool} {fl : Bool}
    (hn : IsNode D o W fl) : IsDyck W ∧ o + W.length ≤ D.length ∧
      ∀ j < W.length, D.getD (o + j) false = xor fl (W.getD j false) := by
  induction hn with
  | root => exact ⟨hD, by simp, fun j _ => by simp⟩
  | @child o W fl o' h oE fl' hn ho hE hok ih =>
    obtain ⟨hW, hlen, hbits⟩ := ih
    have hh := hills_spec hW ho
    refine ⟨children_dyck h hh.1 hh.2 oE hE, by have := hill_getD W ho _ hok.2.1; omega,
      fun j hj => ?_⟩
    obtain ⟨h1, h2⟩ := hok.1 j hj
    obtain ⟨h3, h4⟩ := hill_getD W ho _ h1
    rw [show o + o' + oE.1 + j = o + (o' + (oE.1 + j)) by omega, hbits _ h3, ← h4, h2]
    cases fl <;> cases fl' <;> simp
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
      exact ⟨o2, W2, fl2, o2', h2, hn2, ho2, by rw [Gl.shift_shift, Gl.shift_shift, ← he]⟩
theorem glider_node {D : List Bool} (hD : IsDyck D) (g : Gl) (hg : g ∈ gamma D) :
    ∃ o W fl o' h, IsNode D o W fl ∧ (o', h) ∈ hills W ∧
      g = (Gl.mk (ups h) (dns h)).shift (o + o') := by
  obtain ⟨o2, W2, fl2, o2', h2, hn2, ho2, he⟩ := glider_node_aux hD _ IsNode.root g hg
  exact ⟨o2, W2, fl2, o2', h2, hn2, ho2, by rwa [MMN.N8Copy.shift_zero] at he⟩
theorem node_gamma {D : List Bool} (hD : IsDyck D) {o : ℕ} {W : List Bool} {fl : Bool}
    (hn : IsNode D o W fl) : ∀ g ∈ gamma W, g.shift o ∈ gamma D := by
  induction hn with
  | root => intro g hg; rwa [MMN.N8Copy.shift_zero]
  | @child o W fl o' h oE fl' hn ho hE hok ih =>
    intro g hg
    obtain ⟨hW, -, -⟩ := node_spec hD hn
    have hh := hills_spec hW ho
    have hsh := children_short h hh.1 hh.2 oE hE
    have hl := hills_length_le ho
    unfold gamma at hg
    rw [gammaF_fuel _ W.length _ (children_dyck h hh.1 hh.2 oE hE) (by omega) (by omega)] at hg
    simpa only [Gl.shift_shift, add_assoc] using ih _ (mem_gammaF_child ho hE hg)
theorem node_glider {D : List Bool} (hD : IsDyck D) {o : ℕ} {W : List Bool} {fl : Bool}
    (hn : IsNode D o W fl) {o' : ℕ} {h : List Bool} (ho : (o', h) ∈ hills W) :
    (Gl.mk (ups h) (dns h)).shift (o + o') ∈ gamma D := by
  simpa only [Gl.shift_shift] using node_gamma hD hn _ (root_mem_gamma ho)
end MMN.N8Step
