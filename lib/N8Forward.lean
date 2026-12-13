import N8SiblingV

/-! N8 step: S2d (sibling) and S3 (the moving case) at the vertex level. -/

namespace MMN.N8Step

open KneserW KneserFactor MMN.Glider Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem cast_add' (st : Fin n) (m k : ℕ) :
    st + ((m : ℕ) : Fin n) + ((k : ℕ) : Fin n) = st + ((m + k : ℕ) : Fin n) := by
  push_cast; ring

/-- The position right after a block of a cut word is not a block position. -/
theorem after_block {x : Finset (Fin n)} (hx : 2 * x.card < n) {Ds : List (List Bool)}
    (hD : ∀ D ∈ Ds, IsDyck D) (hword : (word x).rotate (cut0 x).val = xU Ds)
    (hfac : (word (fac x)).rotate (cut0 x).val = fU Ds) {oD : ℕ × List Bool}
    (hoD : oD ∈ blocks (xU Ds)) :
    cut0 x + ((oD.1 + oD.2.length : ℕ) : Fin n) ∉ x ∧
      cut0 x + ((oD.1 + oD.2.length : ℕ) : Fin n) ∉ fac x := by
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  obtain ⟨hle, h⟩ := blocks_sep Ds hD oD hoD
  rcases lt_or_eq_of_le hle with hlt | heq
  · rcases h with h | ⟨h1, h2⟩
    · omega
    rw [hlen] at hlt
    rw [rotate_bit x _ _ hword _ hlt] at h1
    rw [rotate_bit (fac x) _ _ hfac _ hlt] at h2
    simp only [decide_eq_false_iff_not] at h1 h2
    exact ⟨h1, h2⟩
  · rw [heq, hlen, Fin.natCast_self, add_zero]; exact cut0_spec x hx

/-- S2d for any speed. -/
theorem sibling_slow {x : Finset (Fin n)} (hx : 2 * x.card < n) {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hn : st ∈ x)
    (h1 : ∀ j < a, st + ((2 * a + j : ℕ) : Fin n) ∈ x)
    (hz : ∀ j < a, st + ((3 * a + j : ℕ) : Fin n) ∈ fac x) :
    SlowBlock x a (st + ((2 * a : ℕ) : Fin n)) := by
  classical
  have ha := hs.speed_pos hx
  obtain ⟨Ds, -, hD, hword, hfac⟩ := cut_exists x hx (cut0 x) (cut0_spec x hx).1 (cut0_spec x hx).2
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  obtain ⟨oD, hoD, o, W, o', hnd, ho, hst⟩ := hs.node hx hn hD hword
  have hDy : IsDyck oD.2 := cut_blocks_dyck x hx oD (by rw [hword]; exact hoD)
  obtain ⟨hW, hWl, -⟩ := node_spec hDy hnd
  have hmne : mountain a ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hend := hills_end ho hmne
  rw [mountain_length] at hend
  set E := o + o' + 2*a with hE
  have hvert : ∀ j, cut0 x + ((oD.1 + (E + j) : ℕ) : Fin n) = st + ((2 * a + j : ℕ) : Fin n) := by
    intro j; rw [← hst, hE]; push_cast; ring
  have hxb : ∀ j < 2*a, st + ((2 * a + j : ℕ) : Fin n) ∈ x ∨
      st + ((2 * a + j : ℕ) : Fin n) ∈ fac x := by
    intro j hj
    by_cases hja : j < a
    · exact Or.inl (h1 j hja)
    · right; have := hz (j - a) (by omega)
      rwa [show 3 * a + (j - a) = 2 * a + j by omega] at this
  have hin : ∀ j < 2*a, E + j < oD.2.length := by
    intro j hj
    by_contra hge
    have hj0 : oD.2.length - E < 2*a := by omega
    have := after_block hx hD hword hfac hoD
    rw [show oD.1 + oD.2.length = oD.1 + (E + (oD.2.length - E)) by omega, hvert] at this
    rcases hxb _ hj0 with h | h
    · exact this.1 h
    · exact this.2 h
  have hbits : ∀ j < 2*a, o + o' + 2*a + j < oD.2.length ∧
      oD.2.getD (o + o' + 2*a + j) false = decide (j < a) := by
    intro j hj
    refine ⟨hin j hj, ?_⟩
    obtain ⟨h3, h4⟩ := block_getD _ hoD (E + j) (hin j hj)
    rw [h4, rotate_bit x (cut0 x) _ hword _ (by rw [hlen] at h3; exact h3), hvert]
    by_cases hja : j < a
    · rw [decide_eq_true (h1 j hja)]; simp [hja]
    · have := hz (j - a) (by omega)
      rw [show 3 * a + (j - a) = 2 * a + j by omega] at this
      have hnx : st + ((2 * a + j : ℕ) : Fin n) ∉ x := fun hm =>
        Finset.disjoint_left.mp (disjoint_fac x hx) hm this
      rw [decide_eq_false hnx]; simp [hja]
  have hg := sibling_list hDy ha hnd rfl ho hbits
  have := slowBlock_of_root hword hoD hg
  rwa [show oD.1 + (o + o' + 2*a) = oD.1 + (E + 0) by omega, hvert, Nat.add_zero] at this

/-- The letter right after a non-inverted block glider is a one or an unmatched zero. -/
theorem after_glider {x : Finset (Fin n)} (hx : 2 * x.card < n) {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hn : st ∈ x) :
    st + ((2 * a : ℕ) : Fin n) ∈ x ∨
      (st + ((2 * a : ℕ) : Fin n) ∉ x ∧ st + ((2 * a : ℕ) : Fin n) ∉ fac x) := by
  classical
  have ha := hs.speed_pos hx
  obtain ⟨Ds, -, hD, hword, hfac⟩ := cut_exists x hx (cut0 x) (cut0_spec x hx).1 (cut0_spec x hx).2
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  obtain ⟨oD, hoD, o, W, o', hnd, ho, hst⟩ := hs.node hx hn hD hword
  have hDy : IsDyck oD.2 := cut_blocks_dyck x hx oD (by rw [hword]; exact hoD)
  obtain ⟨hW, hWl, hWb⟩ := node_spec hDy hnd
  have hmne : mountain a ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hend := hills_end ho hmne
  rw [mountain_length] at hend
  have hv : ∀ t, cut0 x + ((oD.1 + (o + o' + 2*a) + t : ℕ) : Fin n) =
      st + ((2 * a + t : ℕ) : Fin n) := by
    intro t; rw [← hst]; push_cast; ring
  -- the letter of the block right after the mountain, if any
  have hone : o + o' + 2*a < oD.2.length → oD.2.getD (o + o' + 2*a) false = true := by
    intro hlt
    by_cases hW2 : o' + 2*a < W.length
    · obtain ⟨h', ho'⟩ := hills_next hW ho (by simpa using hW2)
      rw [mountain_length] at ho'
      have hh := hills_spec hW ho'
      obtain ⟨h3, h4⟩ := hill_getD W ho' 0 (List.length_pos_iff.mpr hh.2)
      rw [show o + o' + 2*a = o + (o' + 2*a + 0) by omega, hWb _ h3, ← h4, dyck_head hh.1 hh.2]
      rfl
    · rcases node_next hDy hnd with ⟨rfl, rfl, -⟩ | ⟨-, h2⟩
      · omega
      · rw [show o + o' + 2*a = o + W.length by omega, h2]; rfl
  rcases lt_or_eq_of_le (show o + o' + 2*a ≤ oD.2.length by omega) with hlt | heq
  · left
    obtain ⟨h3, h4⟩ := block_getD _ hoD _ hlt
    have := hone hlt
    rw [h4, rotate_bit x (cut0 x) _ hword _ (by rw [hlen] at h3; exact h3)] at this
    have h5 := hv 0
    simp only [Nat.add_zero] at h5
    rw [h5] at this
    simpa using this
  · right
    have := after_block hx hD hword hfac hoD
    have h5 := hv 0
    simp only [Nat.add_zero] at h5
    rw [← heq, h5] at this
    exact this

/-- An unmatched zero followed by a zero: the second zero is unmatched too. -/
theorem unmatched_succ {x : Finset (Fin n)} (hx : 2 * x.card < n) {p : Fin n} (hp : p ∉ x)
    (hpf : p ∉ fac x) (hq : p + 1 ∉ x) : p + 1 ∉ fac x := by
  have h0 : hY x p = 0 := by
    by_contra h
    exact hpf ((mem_fac_iff_hY_pos x hx p hp).mpr (by omega))
  rw [mem_fac_iff_hY_pos x hx _ hq, hY_succ x hx, if_neg hp, h0]
  omega

end MMN.N8Step
