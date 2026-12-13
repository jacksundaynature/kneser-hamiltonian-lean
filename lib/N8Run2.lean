import N8Run

/-! N8 step, S2b/c (RUN_a) at the vertex level. -/

namespace MMN.N8Step

open KneserW KneserFactor MMN.Glider Fin.CommRing

variable {n : ℕ} [NeZero n]

private theorem positive_fold_min (xs : List ℕ) (hne : xs ≠ [])
    (hpos : ∀ a ∈ xs, 0 < a) :
    xs.foldr (fun a b => if b = 0 then a else min a b) 0 ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases he : xs = []
    · subst xs; simp
    · have ht := ih he (fun b hb => hpos b (by simp [hb]))
      have hp := hpos _ (List.mem_cons_of_mem a ht)
      rw [List.foldr_cons, if_neg (by omega)]
      rcases le_total a (xs.foldr (fun a b => if b = 0 then a else min a b) 0) with h | h
      · rw [Nat.min_eq_left h]; exact List.mem_cons_self
      · rw [Nat.min_eq_right h]; exact List.mem_cons_of_mem a ht

theorem vmin_attained' (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : ∃ g ∈ gliders x, g.speed = vmin x := by
  have hne : gliders x ≠ [] := by
    obtain ⟨p,hp⟩ := Finset.card_pos.mp hpos
    have hm := (gliders_partition x hx).2 p |>.mpr (Or.inl hp)
    intro he
    simp [he] at hm
  have hn : (gliders x).map GlV.speed ≠ [] := by simpa using hne
  have hp : ∀ a ∈ (gliders x).map GlV.speed, 0 < a := by
    intro a ha
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
    exact (gliders_wf x hx g hg).2
  exact List.mem_map.mp (positive_fold_min _ hn hp)

private theorem range_filter_lt_length (N m : ℕ) :
    ((List.range N).filter fun s => decide (s < m)).length = min N m := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.filter_append, List.length_append,
      List.filter_cons, List.filter_nil]
    split_ifs <;> simp_all <;> omega

/-- The Q-based speed is the minimum glider speed. -/
theorem v1_eq_vmin' (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : v1 x = vmin x := by
  obtain ⟨g,hg,he⟩ := vmin_attained' x hx hpos
  have hbound : vmin x ≤ n := by
    have hd := (List.nodup_flatMap.mp (gliders_partition x hx).1).1 g hg
    have := hd.of_append_left.length_le_card
    simp only [Fintype.card_fin] at this
    simp only [GlV.speed] at he
    omega
  have hlen : (gliders x).length = nu x := by
    have hf : (gliders x).filter (fun g => decide (0 < g.speed)) = gliders x := by
      apply List.filter_eq_self.mpr
      intro g hg
      exact decide_eq_true (gliders_wf x hx g hg).2
    simpa only [hf, nu] using gliders_VW x hx 0
  have hh : ∀ s, Q s (word x) - Q (s + 1) (word x) = nu x ↔ s < vmin x := by
    intro s
    rw [← gliders_VW x hx s, ← hlen, List.length_filter_eq_length_iff]
    constructor
    · intro h
      have hs := h g hg
      simpa only [decide_eq_true_eq, he] using hs
    · intro h q hq
      exact decide_eq_true (h.trans_le (vmin_le x hx q hq))
  simp only [v1, hh]
  rw [range_filter_lt_length, Nat.min_eq_right hbound]

theorem v1_pos' (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card) : 0 < v1 x := by
  obtain ⟨g,hg,he⟩ := vmin_attained' x hx hpos
  rw [v1_eq_vmin' x hx hpos, ← he]
  exact (gliders_wf x hx g hg).2

theorem v1_le_speed (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (g : GlV n) (hg : g ∈ gliders x) : v1 x ≤ g.speed := by
  rw [v1_eq_vmin' x hx hpos]; exact vmin_le x hx g hg

/-- The blocks of the fixed cut are good. -/
theorem cut0_blocks_good (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D)
    (hword : (word x).rotate (cut0 x).val = xU Ds) : ∀ D ∈ Ds, IsDyck D ∧ Good (v1 x) D := by
  intro D hDm
  refine ⟨hD D hDm, ?_⟩
  have hD' : D ∈ (blocks (xU Ds)).map Prod.snd := by rw [blocks_xU_words Ds hD]; exact hDm
  obtain ⟨oD, hoD, rfl⟩ := List.mem_map.mp hD'
  apply good_of_speed (v1 x) (v1_pos' x hx hpos) _ _ le_rfl (hD _ hDm)
  intro g hg
  have hm : (⟨g.A.map fun a => cut0 x + ((oD.1 + a : ℕ) : Fin n),
      g.B.map fun b => cut0 x + ((oD.1 + b : ℕ) : Fin n)⟩ : GlV n) ∈ gliders x := by
    simp only [gliders]
    exact List.mem_flatMap.mpr ⟨oD, by rw [hword]; exact hoD, List.mem_map.mpr ⟨g, hg, rfl⟩⟩
  have := v1_le_speed x hx hpos _ hm
  simpa [GlV.speed, Gl.speed] using this

theorem rotate_bit (x : Finset (Fin n)) (c : Fin n) (L : List Bool)
    (h : (word x).rotate c.val = L) (t : ℕ) (ht : t < n) :
    L.getD t false = decide (c + (t : Fin n) ∈ x) := by
  rw [← h, word_rotate_getD x c t ht]

/-- S2b (RUN_a, peaks). -/
theorem peak_run (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (p : Fin n) (hp : p ∈ x) (hq : p + 1 ∉ x) :
    ∀ j < v1 x, p - (j : Fin n) ∈ x ∧ p + ((1 + j : ℕ) : Fin n) ∈ fac x := by
  classical
  set c := cut0 x
  obtain ⟨Ds, -, hD, hword, hfac⟩ := cut_exists x hx c (cut0_spec x hx).1 (cut0_spec x hx).2
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  have hg := cut0_blocks_good x hx hpos Ds hD hword
  set i := off c p
  have hci : c + (i : Fin n) = p := add_off c p
  have hin : i < n := off_lt c p
  have h1 : (xU Ds).getD i false = true := by
    rw [rotate_bit x c _ hword i hin, hci]; simp [hp]
  have hi1 : i + 1 < n := by
    by_contra hc
    have he : i = (xU Ds).length - 1 := by omega
    rw [he, xU_last_false Ds hD (by omega)] at h1
    exact absurd h1 (by simp)
  have h0 : (xU Ds).getD (i+1) false = false := by
    rw [rotate_bit x c _ hword (i+1) hi1, Nat.cast_succ, ← add_assoc, hci]; simp [hq]
  obtain ⟨hb, hf⟩ := xU_peak (v1 x) Ds hg i (by omega) h1 h0
  intro j hj
  constructor
  · obtain ⟨h2, h3⟩ := hb j hj
    rw [rotate_bit x c _ hword (i - j) (by omega)] at h3
    have he : c + ((i - j : ℕ) : Fin n) = p - (j : Fin n) := by
      rw [Nat.cast_sub h2, ← hci]; ring
    rw [he] at h3
    simpa using h3
  · obtain ⟨h2, h3⟩ := hf j hj
    rw [rotate_bit (fac x) c _ hfac (i + 1 + j) (by omega)] at h3
    have he : c + ((i + 1 + j : ℕ) : Fin n) = p + ((1 + j : ℕ) : Fin n) := by
      rw [← hci]; push_cast; ring
    rw [he] at h3
    simpa using h3

/-- S2c (RUN_a, matched valleys). -/
theorem valley_run (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (p : Fin n) (hp : p ∈ fac x) (hq : p + 1 ∈ x) :
    ∀ j < v1 x, p - (j : Fin n) ∈ fac x ∧ p + ((1 + j : ℕ) : Fin n) ∈ x := by
  classical
  set c := cut0 x
  obtain ⟨Ds, -, hD, hword, hfac⟩ := cut_exists x hx c (cut0_spec x hx).1 (cut0_spec x hx).2
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  have hg := cut0_blocks_good x hx hpos Ds hD hword
  set i := off c p
  have hci : c + (i : Fin n) = p := add_off c p
  have hin : i < n := off_lt c p
  have h1 : (fU Ds).getD i false = true := by
    rw [rotate_bit (fac x) c _ hfac i hin, hci]; simp [hp]
  have hi1 : i + 1 < n := by
    by_contra hc
    have he : p + 1 = c := by
      rw [← hci, add_assoc]
      have : ((i : ℕ) : Fin n) + 1 = ((i + 1 : ℕ) : Fin n) := by push_cast; ring
      rw [this, show i + 1 = n by omega, Fin.natCast_self, add_zero]
    rw [he] at hq
    exact (cut0_spec x hx).1 hq
  have h0 : (xU Ds).getD (i+1) false = true := by
    rw [rotate_bit x c _ hword (i+1) hi1, Nat.cast_succ, ← add_assoc, hci]; simp [hq]
  obtain ⟨hb, hf⟩ := xU_valley (v1 x) Ds hg i (by omega) h1 h0
  intro j hj
  constructor
  · obtain ⟨h2, h3⟩ := hb j hj
    rw [rotate_bit (fac x) c _ hfac (i - j) (by omega)] at h3
    have he : c + ((i - j : ℕ) : Fin n) = p - (j : Fin n) := by
      rw [Nat.cast_sub h2, ← hci]; ring
    rw [he] at h3
    simpa using h3
  · obtain ⟨h2, h3⟩ := hf j hj
    rw [rotate_bit x c _ hword (i + 1 + j) (by omega)] at h3
    have he : c + ((i + 1 + j : ℕ) : Fin n) = p + ((1 + j : ℕ) : Fin n) := by
      rw [← hci]; push_cast; ring
    rw [he] at h3
    simpa using h3

end MMN.N8Step
