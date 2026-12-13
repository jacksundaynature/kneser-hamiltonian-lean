import N8Base
namespace MMN.N8Step
open KneserW
def SameBack (L : List Bool) (i a : ℕ) : Prop :=
  ∀ j < a, j ≤ i ∧ L.getD (i - j) false = L.getD i false
def SameFwd (L : List Bool) (i a : ℕ) : Prop :=
  ∀ j < a, i + j < L.length ∧ L.getD (i + j) false = L.getD i false
def Good (a : ℕ) (L : List Bool) : Prop :=
  (∀ i, i + 1 < L.length → L.getD i false ≠ L.getD (i+1) false →
      SameBack L i a ∧ SameFwd L (i+1) a) ∧
  (L = [] ∨ (SameFwd L 0 a ∧ SameBack L (L.length - 1) a))
theorem getD_app_lt (L1 L2 : List Bool) {i : ℕ} (h : i < L1.length) :
    (L1 ++ L2).getD i false = L1.getD i false := by grind
theorem getD_app_ge (L1 L2 : List Bool) {i : ℕ} (h : L1.length ≤ i) :
    (L1 ++ L2).getD i false = L2.getD (i - L1.length) false := by grind
theorem Good.append {a : ℕ} {L1 L2 : List Bool} (h1 : Good a L1) (h2 : Good a L2) :
    Good a (L1 ++ L2) := by
  obtain ⟨c1, e1⟩ := h1
  obtain ⟨c2, e2⟩ := h2
  refine ⟨fun i hi hne => ?_, ?_⟩
  · simp only [List.length_append] at hi
    by_cases hA : i + 1 < L1.length
    · rw [getD_app_lt _ _ (by omega), getD_app_lt _ _ hA] at hne
      obtain ⟨hb, hf⟩ := c1 i hA hne
      exact ⟨fun j hj => by grind [SameBack, getD_app_lt], fun j hj => by grind [SameFwd, getD_app_lt]⟩
    by_cases hB : L1.length ≤ i
    · rw [getD_app_ge _ _ hB, getD_app_ge _ _ (by omega),
        show i + 1 - L1.length = i - L1.length + 1 by omega] at hne
      obtain ⟨hb, hf⟩ := c2 (i - L1.length) (by omega) hne
      exact ⟨fun j hj => by grind [SameBack, getD_app_ge], fun j hj => by
        have : i + 1 + j - L1.length = i - L1.length + 1 + j := by omega
        grind [SameFwd, getD_app_ge]⟩
    have hL1 : L1 ≠ [] := by rintro rfl; simp at hA hB
    have hL2 : L2 ≠ [] := by rintro rfl; simp at hi; omega
    obtain ⟨-, hb⟩ := e1.resolve_left hL1
    obtain ⟨hf, -⟩ := e2.resolve_left hL2
    have := List.length_pos_iff.mpr hL2
    exact ⟨fun j hj => by grind [SameBack, getD_app_lt], fun j hj => by grind [SameFwd, getD_app_ge]⟩
  · rcases e1 with rfl | ⟨hf1, hb1⟩
    · simpa using e2
    rcases eq_or_ne L2 [] with rfl | hL2
    · simpa using Or.inr ⟨hf1, hb1⟩
    obtain ⟨-, hb2⟩ := e2.resolve_left hL2
    have := List.length_pos_iff.mpr hL2
    right
    exact ⟨fun j hj => by grind [SameFwd, getD_app_lt], fun j hj => by grind [SameBack, getD_app_ge]⟩
theorem good_nil (a : ℕ) : Good a [] := ⟨fun i hi => by simp at hi, Or.inl rfl⟩
theorem getD_map_not (L : List Bool) {i : ℕ} (h : i < L.length) :
    (L.map not).getD i false = !(L.getD i false) := by grind
theorem Good.map_not {a : ℕ} {L : List Bool} (hg : Good a L) : Good a (L.map not) := by
  obtain ⟨c, e⟩ := hg
  refine ⟨fun i hi hne => ?_, ?_⟩
  · simp only [List.length_map] at hi
    rw [getD_map_not _ (by omega), getD_map_not _ hi] at hne
    obtain ⟨hb, hf⟩ := c i hi (by simpa using hne)
    exact ⟨fun j hj => by grind [SameBack, getD_map_not], fun j hj => by grind [SameFwd, getD_map_not]⟩
  · rcases e with rfl | ⟨hf, hb⟩
    · simp
    · right
      exact ⟨fun j hj => by grind [SameFwd, getD_map_not], fun j hj => by grind [SameBack, getD_map_not]⟩
theorem good_replicate {a r : ℕ} (hr : a ≤ r) (b : Bool) : Good a (List.replicate r b) := by
  refine ⟨by grind, ?_⟩
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · grind
  · exact .inr ⟨fun j hj => by grind, fun j hj => by grind⟩
theorem Good.cons_same {a : ℕ} {L : List Bool} (hg : Good a L) (hne : L ≠ [])
    (b : Bool) (hb : L.getD 0 false = b) : Good a (b :: L) := by
  obtain ⟨c, e⟩ := hg
  obtain ⟨hf, hbk⟩ := e.resolve_left hne
  have hp := List.length_pos_iff.mpr hne
  have gs : ∀ i, (b :: L).getD (i+1) false = L.getD i false := by intro i; simp
  refine ⟨fun i hi hne' => ?_, .inr ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · rcases i with _ | i
    · exact absurd (by rw [gs, hb]; rfl) hne'
    · rw [gs, gs] at hne'
      obtain ⟨hb', hf'⟩ := c i (by simpa using hi) hne'
      exact ⟨fun j hj => by grind [SameBack], fun j hj => by grind [SameFwd]⟩
  · rcases j with _ | j
    · simp
    · grind [SameFwd]
  · grind [SameBack]
end MMN.N8Step
