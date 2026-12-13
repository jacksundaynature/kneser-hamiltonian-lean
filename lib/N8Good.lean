import N8Base

/-! N8 step, toward S2b/c: words all of whose maximal runs have length at least `a`
(`Good a`), and their closure under concatenation and complement. -/

namespace MMN.N8Step

open KneserW

/-- The run ending at `i` has at least `a` letters. -/
def SameBack (L : List Bool) (i a : ℕ) : Prop :=
  ∀ j < a, j ≤ i ∧ L.getD (i - j) false = L.getD i false

/-- The run starting at `i` has at least `a` letters (inside `L`). -/
def SameFwd (L : List Bool) (i a : ℕ) : Prop :=
  ∀ j < a, i + j < L.length ∧ L.getD (i + j) false = L.getD i false

/-- Every maximal run of `L` has length at least `a`. -/
def Good (a : ℕ) (L : List Bool) : Prop :=
  (∀ i, i + 1 < L.length → L.getD i false ≠ L.getD (i+1) false →
      SameBack L i a ∧ SameFwd L (i+1) a) ∧
  (L = [] ∨ (SameFwd L 0 a ∧ SameBack L (L.length - 1) a))

theorem getD_app_lt (L1 L2 : List Bool) {i : ℕ} (h : i < L1.length) :
    (L1 ++ L2).getD i false = L1.getD i false := List.getD_append _ _ _ _ h

theorem getD_app_ge (L1 L2 : List Bool) {i : ℕ} (h : L1.length ≤ i) :
    (L1 ++ L2).getD i false = L2.getD (i - L1.length) false := List.getD_append_right _ _ _ _ h

theorem Good.append {a : ℕ} {L1 L2 : List Bool} (h1 : Good a L1) (h2 : Good a L2) :
    Good a (L1 ++ L2) := by
  obtain ⟨c1, e1⟩ := h1
  obtain ⟨c2, e2⟩ := h2
  have hlen : (L1 ++ L2).length = L1.length + L2.length := List.length_append
  constructor
  · intro i hi hne
    rw [hlen] at hi
    by_cases hA : i + 1 < L1.length
    · rw [getD_app_lt _ _ (by omega), getD_app_lt _ _ hA] at hne
      obtain ⟨hb, hf⟩ := c1 i hA hne
      constructor
      · intro j hj
        obtain ⟨h1, h2⟩ := hb j hj
        refine ⟨h1, ?_⟩
        rw [getD_app_lt _ _ (by omega), getD_app_lt _ _ (by omega), h2]
      · intro j hj
        obtain ⟨h1, h2⟩ := hf j hj
        refine ⟨by rw [hlen]; omega, ?_⟩
        rw [getD_app_lt _ _ h1, getD_app_lt _ _ hA, h2]
    by_cases hB : L1.length ≤ i
    · rw [getD_app_ge _ _ hB, getD_app_ge _ _ (by omega)] at hne
      have hi' : i - L1.length + 1 < L2.length := by omega
      rw [show i + 1 - L1.length = i - L1.length + 1 by omega] at hne
      obtain ⟨hb, hf⟩ := c2 (i - L1.length) hi' hne
      constructor
      · intro j hj
        obtain ⟨h1, h2⟩ := hb j hj
        refine ⟨by omega, ?_⟩
        rw [getD_app_ge _ _ (by omega), getD_app_ge _ _ hB,
          show i - j - L1.length = i - L1.length - j by omega, h2]
      · intro j hj
        obtain ⟨h1, h2⟩ := hf j hj
        refine ⟨by rw [hlen]; omega, ?_⟩
        rw [getD_app_ge _ _ (by omega), getD_app_ge _ _ (by omega),
          show i + 1 + j - L1.length = i - L1.length + 1 + j by omega,
          show i + 1 - L1.length = i - L1.length + 1 by omega, h2]
    · -- the junction
      have hi1 : i + 1 = L1.length := by omega
      have hL1 : L1 ≠ [] := by intro h; simp [h] at hi1
      have hL2 : L2 ≠ [] := by intro h; simp [h] at hi; omega
      obtain ⟨-, hb⟩ := e1.resolve_left hL1
      obtain ⟨hf, -⟩ := e2.resolve_left hL2
      constructor
      · intro j hj
        obtain ⟨h1, h2⟩ := hb j hj
        refine ⟨by omega, ?_⟩
        rw [getD_app_lt _ _ (by omega), getD_app_lt _ _ (by omega),
          show i = L1.length - 1 by omega, h2]
      · intro j hj
        obtain ⟨h1, h2⟩ := hf j hj
        refine ⟨by rw [hlen]; omega, ?_⟩
        rw [getD_app_ge _ _ (by omega), getD_app_ge _ _ (by omega),
          show i + 1 + j - L1.length = 0 + j by omega,
          show i + 1 - L1.length = 0 by omega, h2]
  · by_cases hL1 : L1 = []
    · subst hL1; simpa using e2
    by_cases hL2 : L2 = []
    · subst hL2; simpa using e1
    right
    obtain ⟨hf1, -⟩ := e1.resolve_left hL1
    obtain ⟨-, hb2⟩ := e2.resolve_left hL2
    have hp1 := List.length_pos_iff.mpr hL1
    have hp2 := List.length_pos_iff.mpr hL2
    constructor
    · intro j hj
      obtain ⟨h1, h2⟩ := hf1 j hj
      refine ⟨by rw [hlen]; omega, ?_⟩
      rw [getD_app_lt _ _ h1, getD_app_lt _ _ hp1, h2]
    · intro j hj
      obtain ⟨h1, h2⟩ := hb2 j hj
      refine ⟨by rw [hlen]; omega, ?_⟩
      rw [hlen, getD_app_ge _ _ (by omega), getD_app_ge _ _ (by omega),
        show L1.length + L2.length - 1 - j - L1.length = L2.length - 1 - j by omega,
        show L1.length + L2.length - 1 - L1.length = L2.length - 1 by omega, h2]

theorem good_nil (a : ℕ) : Good a [] := ⟨fun i hi => by simp at hi, Or.inl rfl⟩

theorem getD_map_not (L : List Bool) {i : ℕ} (h : i < L.length) :
    (L.map not).getD i false = !(L.getD i false) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem Good.map_not {a : ℕ} {L : List Bool} (hg : Good a L) : Good a (L.map not) := by
  obtain ⟨c, e⟩ := hg
  have hl : (L.map not).length = L.length := List.length_map _
  constructor
  · intro i hi hne
    rw [hl] at hi
    rw [getD_map_not _ (by omega), getD_map_not _ hi] at hne
    obtain ⟨hb, hf⟩ := c i hi (by intro h; exact hne (by rw [h]))
    constructor
    · intro j hj
      obtain ⟨h1, h2⟩ := hb j hj
      exact ⟨h1, by rw [getD_map_not _ (by omega), getD_map_not _ (by omega), h2]⟩
    · intro j hj
      obtain ⟨h1, h2⟩ := hf j hj
      exact ⟨by rw [hl]; exact h1, by rw [getD_map_not _ h1, getD_map_not _ hi, h2]⟩
  · by_cases hL : L = []
    · left; simp [hL]
    rcases e with h | ⟨hf, hb⟩
    · exact absurd h hL
    · right
      have hp := List.length_pos_iff.mpr hL
      constructor
      · intro j hj
        obtain ⟨h1, h2⟩ := hf j hj
        exact ⟨by rw [hl]; exact h1, by rw [getD_map_not _ h1, getD_map_not _ (by omega), h2]⟩
      · intro j hj
        obtain ⟨h1, h2⟩ := hb j hj
        refine ⟨by rw [hl]; exact h1, ?_⟩
        rw [hl, getD_map_not _ (by omega), getD_map_not _ (by omega), h2]

theorem good_replicate {a r : ℕ} (hr : a ≤ r) (b : Bool) : Good a (List.replicate r b) := by
  have hget : ∀ i, i < r → (List.replicate r b).getD i false = b := by
    intro i hi; simp [List.getD_eq_getElem?_getD, hi]
  constructor
  · intro i hi hne
    simp only [List.length_replicate] at hi
    exact absurd ((hget i (by omega)).trans (hget (i+1) hi).symm) hne
  · rcases Nat.eq_zero_or_pos r with h0 | h0
    · left; simp [h0]
    · right
      simp only [List.length_replicate]
      constructor
      · intro j hj
        exact ⟨by simp; omega, by rw [hget _ (by omega), hget _ (by omega)]⟩
      · intro j hj
        exact ⟨by omega, by rw [hget _ (by omega), hget _ (by omega)]⟩

/-- Prepending a letter equal to the first letter of a nonempty good word. -/
theorem Good.cons_same {a : ℕ} {L : List Bool} (hg : Good a L) (hne : L ≠ [])
    (b : Bool) (hb : L.getD 0 false = b) : Good a (b :: L) := by
  have h := (good_replicate (r := 1) (a := 1) le_rfl b)
  obtain ⟨c, e⟩ := hg
  obtain ⟨hf, hbk⟩ := e.resolve_left hne
  have hp := List.length_pos_iff.mpr hne
  have gs : ∀ i, (b :: L).getD (i+1) false = L.getD i false := by intro i; simp
  have g0 : (b :: L).getD 0 false = b := by simp
  constructor
  · intro i hi hne'
    simp only [List.length_cons] at hi
    rcases i with _ | i
    · rw [g0, gs, hb] at hne'; exact absurd rfl hne'
    · rw [gs, gs] at hne'
      obtain ⟨hb', hf'⟩ := c i (by omega) hne'
      constructor
      · intro j hj
        obtain ⟨h1, h2⟩ := hb' j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 - j = (i - j) + 1 by omega, gs, gs, h2]
      · intro j hj
        obtain ⟨h1, h2⟩ := hf' j hj
        refine ⟨by simp; omega, ?_⟩
        rw [show i + 1 + 1 + j = (i + 1 + j) + 1 by omega, gs, gs, h2]
  · right
    constructor
    · intro j hj
      rcases j with _ | j
      · exact ⟨by simp, by simp⟩
      · obtain ⟨h1, h2⟩ := hf j (by omega)
        refine ⟨by simp; omega, ?_⟩
        rw [Nat.zero_add, gs]; rw [Nat.zero_add] at h2; rw [h2, hb, g0]
    · intro j hj
      simp only [List.length_cons, Nat.add_sub_cancel]
      obtain ⟨h1, h2⟩ := hbk j hj
      refine ⟨by omega, ?_⟩
      have e1 : L.length - j = (L.length - 1 - j) + 1 := by omega
      have e2 : L.length = (L.length - 1) + 1 := by omega
      rw [e1, gs]
      conv_rhs => rw [e2, gs]
      exact h2

theorem Good.replicate_append {a : ℕ} {L : List Bool} (hg : Good a L) (hne : L ≠ [])
    (b : Bool) (hb : L.getD 0 false = b) (r : ℕ) : Good a (List.replicate r b ++ L) := by
  induction r with
  | zero => simpa using hg
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append]
    apply ih.cons_same (by simp [hne])
    rcases r with _ | r
    · simpa using hb
    · simp

end MMN.N8Step
