import N8Sibling3

/-! N8 step, S2d at the vertex level, and the translation between block gliders and nodes. -/

namespace MMN.N8Step

open KneserW KneserFactor MMN.Glider Fin.CommRing

/-- A block of a cut word is followed by a separator (or by the end of the word). -/
theorem blocks_sep : ∀ (Ds : List (List Bool)), (∀ D ∈ Ds, IsDyck D) →
    ∀ oD ∈ blocks (xU Ds), oD.1 + oD.2.length ≤ (xU Ds).length ∧
      (oD.1 + oD.2.length = (xU Ds).length ∨
        ((xU Ds).getD (oD.1 + oD.2.length) false = false ∧
          (fU Ds).getD (oD.1 + oD.2.length) false = false))
  | [], _, oD, h => by simp [blocks, xU, isSep] at h
  | D :: Ds, hD, oD, h => by
    rw [blocks_xU_cons D Ds (hD D (by simp))] at h
    rw [xU_cons, fU_cons]
    rcases List.mem_cons.mp h with rfl | h
    · dsimp only
      refine ⟨by simp; omega, ?_⟩
      cases Ds with
      | nil => left; simp [xU]; omega
      | cons E Es =>
        right
        rw [show 1 + D.length = D.length + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
          getD_app_ge _ _ le_rfl, getD_app_ge _ _ (by simp), Nat.sub_self, List.length_map,
          Nat.sub_self, xU_cons, fU_cons]
        simp
    · obtain ⟨oE, hoE, rfl⟩ := List.mem_map.mp h
      obtain ⟨h1, h2⟩ := blocks_sep Ds (fun E hE => hD E (by simp [hE])) oE hoE
      dsimp only
      refine ⟨by simp; omega, ?_⟩
      rw [show D.length + 1 + oE.1 + oE.2.length = (D.length + (oE.1 + oE.2.length)) + 1 by omega,
        List.getD_cons_succ, List.getD_cons_succ, getD_app_ge _ _ (by omega),
        getD_app_ge _ _ (by simp), List.length_map,
        show D.length + (oE.1 + oE.2.length) - D.length = oE.1 + oE.2.length by omega]
      rcases h2 with h2 | h2
      · left; simp only [List.length_cons, List.length_append]; omega
      · right; exact h2

variable {n : ℕ} [NeZero n]

/-- A placed glider of a block. -/
def placeAt (c : Fin n) (o : ℕ) (g : Gl) : GlV n :=
  ⟨g.A.map (fun j => c + ((o + j : ℕ) : Fin n)), g.B.map (fun j => c + ((o + j : ℕ) : Fin n))⟩

theorem placeAt_mem {x : Finset (Fin n)} {Ds : List (List Bool)}
    (hword : (word x).rotate (cut0 x).val = xU Ds) {oD : ℕ × List Bool}
    (hoD : oD ∈ blocks (xU Ds)) {g : Gl} (hg : g ∈ gamma oD.2) :
    placeAt (cut0 x) oD.1 g ∈ gliders x := by
  simp only [gliders]
  exact List.mem_flatMap.mpr ⟨oD, by rw [hword]; exact hoD, List.mem_map.mpr ⟨g, hg, rfl⟩⟩

theorem slowBlock_of_root {x : Finset (Fin n)} {Ds : List (List Bool)}
    (hword : (word x).rotate (cut0 x).val = xU Ds) {oD : ℕ × List Bool}
    (hoD : oD ∈ blocks (xU Ds)) {a e : ℕ}
    (hg : (Gl.mk (List.range a) ((List.range a).map (a+·))).shift e ∈ gamma oD.2) :
    SlowBlock x a (cut0 x + ((oD.1 + e : ℕ) : Fin n)) := by
  refine ⟨_, placeAt_mem hword hoD hg, ?_, ?_, ?_⟩
  · simp [placeAt, GlV.speed, Gl.shift]
  · simp only [placeAt, Gl.shift, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro j _; push_cast; ring
  · simp only [placeAt, Gl.shift, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro j _; push_cast; ring

/-- A non-inverted block glider is a mountain hill of a non-inverted node. -/
theorem SlowBlock.node {x : Finset (Fin n)} (hx : 2 * x.card < n) {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hn : st ∈ x) {Ds : List (List Bool)} (hD : ∀ D ∈ Ds, IsDyck D)
    (hword : (word x).rotate (cut0 x).val = xU Ds) :
    ∃ oD ∈ blocks (xU Ds), ∃ o W o', IsNode oD.2 o W false ∧ (o', mountain a) ∈ hills W ∧
      cut0 x + ((oD.1 + (o + o') : ℕ) : Fin n) = st := by
  classical
  have ha := hs.speed_pos hx
  have hbits := hs.bits hx ha
  have hb : ∀ j < 2*a, decide (st + (j : Fin n) ∈ x) = decide (j < a) := by
    rcases hbits with ⟨-, h1, h0⟩ | ⟨h, -⟩
    · intro j hj
      by_cases hja : j < a
      · simp [h1 j hja, hja]
      · have := h0 (j - a) (by omega)
        rw [Nat.add_sub_cancel' (by omega)] at this
        simp [this, hja]
    · exact absurd hn h
  obtain ⟨g, hg, hsp, hA, -⟩ := hs
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  simp only [gliders] at hg
  obtain ⟨oD, hoD, hmap⟩ := List.mem_flatMap.mp hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hmap
  rw [hword] at hoD
  have hDy : IsDyck oD.2 := by
    have := cut_blocks_dyck x hx oD (by rw [hword]; exact hoD); exact this
  obtain ⟨o, W, fl, o', h, hnd, ho, rfl⟩ := glider_node hDy g0 hg0
  obtain ⟨hW, hWl, hWb⟩ := node_spec hDy hnd
  have hh := hills_spec hW ho
  have hpr := hills_primitive hW ho
  -- the first `A`-step is the first letter of the hill
  have hH := maxH_pos hh.1 hh.2
  have hu0 : lastUp h 1 = 0 := by
    have hs1 := lastUp_spec h le_rfl hH
    have hst := hAt_step h (lastUp h 1) (by have := (peak_spec h).1; omega) false
    rw [hs1.2.1, if_pos rfl, hs1.2.2.1] at hst
    by_contra hne
    have := hpr (lastUp h 1) (by omega) (by have := (peak_spec h).1; omega)
    push_cast at hst; omega
  have hst : cut0 x + ((oD.1 + (o + o') : ℕ) : Fin n) = st := by
    have h1 : ((Gl.mk (ups h) (dns h)).shift (o + o')).A.head? =
        some (o + o' + lastUp h 1) := by
      simp [Gl.shift, ups, List.head?_map, List.head?_range]; omega
    have h2 := congrArg List.head? hA
    simp only [List.head?_map, h1] at h2
    rw [hu0] at h2
    cases a with
    | zero => omega
    | succ a =>
      simp [List.head?_range] at h2
      rw [← h2]; push_cast; ring
  -- positions of the hill in the vertex
  have hpos : ∀ u < h.length, decide (st + (u : Fin n) ∈ x) = xor fl (h.getD u false) := by
    intro u hu
    obtain ⟨h1, h2⟩ := hill_getD W ho u hu
    obtain ⟨h3, h4⟩ := block_getD _ hoD (o + (o' + u)) (by omega)
    rw [h2, ← hWb _ h1, h4, rotate_bit x (cut0 x) _ hword _ (by rw [hlen] at h3; exact h3)]
    congr 2
    rw [← hst]; push_cast; ring
  have hfl : fl = false := by
    have h1 := hpos 0 (List.length_pos_iff.mpr hh.2)
    rw [hb 0 (by omega), dyck_head hh.1 hh.2] at h1
    simp at h1; cases fl <;> simp_all
  subst hfl
  have hm := hill_is_mountain hW ho ha (fun j hj hjl => by
    have := hpos j hjl
    rw [hb j hj] at this
    simpa using this.symm)
  subst hm
  exact ⟨oD, hoD, o, W, o', hnd, ho, hst⟩

end MMN.N8Step
