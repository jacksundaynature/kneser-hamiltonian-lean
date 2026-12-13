import MMNGliderAll

/-! N8 step, part S1: the Motzkin height of a vertex at a boundary (the carry of `fac`). -/

namespace MMN.N8Step

open KneserFactor KneserW MMN.Glider Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

/-! ## Copied definitions (verbatim from `OrderN8.lean` and the N8 modules) -/

def nu (x : Finset (Fin n)) : ℕ := Q 0 (word x) - Q 1 (word x)

def v1 (x : Finset (Fin n)) : ℕ :=
  ((List.range n).filter fun s => decide (Q s (word x) - Q (s + 1) (word x) = nu x)).length

def SlowBlock (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  ∃ g ∈ gliders x, g.speed = a ∧
    g.A = (List.range a).map (fun j : ℕ => st + (j : Fin n)) ∧
    g.B = (List.range a).map (fun j => st + ((a + j : ℕ) : Fin n))

def OpenBlock (a : ℕ) (st : Fin n) (z : Finset (Fin n)) : Prop :=
  (∀ j < a, st + (j : Fin n) ∈ z) ∧
  (∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ z) ∧
  st + ((2 * a : ℕ) : Fin n) ∉ z ∧ st + ((2 * a : ℕ) : Fin n) ∉ fac z

def MinimumForward (x : Finset (Fin n)) : Prop :=
  ∀ st, SlowBlock x (v1 x) st →
    SlowBlock (fac x) (v1 x) st ∨
      (SlowBlock (fac x) (v1 x) (st+(v1 x : Fin n)) ∧
        (¬ SlowBlock x (v1 x) (st+((2*v1 x : ℕ) : Fin n)) →
          OpenBlock (v1 x) (st+(v1 x : Fin n)) (fac x)))

/-- Integer height before `i`: the largest sum of a window ending just before `i`. -/
def hZ (y : Finset (Fin n)) (i : Fin n) : ℤ :=
  (range (n + 1)).sup' ⟨0, by simp⟩ (fun (d : ℕ) => wsum y (i - (d : Fin n)) d)

/-- The Motzkin height of `y` just before position `i`. -/
def hY (y : Finset (Fin n)) (i : Fin n) : ℕ := (hZ y i).toNat

theorem wsum_le_hZ (y : Finset (Fin n)) (i : Fin n) (d : ℕ) (hd : d ≤ n) :
    wsum y (i - (d : Fin n)) d ≤ hZ y i :=
  le_sup' (fun (d : ℕ) => wsum y (i - (d : Fin n)) d) (mem_range.mpr (by omega : d < n + 1))

theorem hZ_nonneg (y : Finset (Fin n)) (i : Fin n) : 0 ≤ hZ y i := by
  have := wsum_le_hZ y i 0 (Nat.zero_le _)
  rwa [wsum_zero] at this

theorem hZ_attained (y : Finset (Fin n)) (i : Fin n) :
    ∃ d, d ≤ n ∧ wsum y (i - (d : Fin n)) d = hZ y i := by
  obtain ⟨d, hd, he⟩ := exists_mem_eq_sup' (s := range (n + 1)) ⟨0, by simp⟩
    (fun (d : ℕ) => wsum y (i - (d : Fin n)) d)
  exact ⟨d, by have := mem_range.mp hd; omega, he.symm⟩

/-- Extending a window ending before `i` by the step at `i`. -/
theorem wsum_back_succ (y : Finset (Fin n)) (i : Fin n) (d : ℕ) :
    wsum y (i + 1 - ((d + 1 : ℕ) : Fin n)) (d + 1) = wsum y (i - (d : Fin n)) d + sgn y i := by
  have h1 : i + 1 - ((d + 1 : ℕ) : Fin n) = i - (d : Fin n) := by push_cast; ring
  rw [h1, wsum_succ]
  congr 2
  ring

theorem hZ_succ (y : Finset (Fin n)) (hy : 2 * y.card < n) (i : Fin n) :
    hZ y (i + 1) = max 0 (hZ y i + sgn y i) := by
  apply le_antisymm
  · apply sup'_le
    intro d hd
    rcases d with _ | d
    · simp [wsum_zero]
    · rw [wsum_back_succ]
      have := wsum_le_hZ y i d (by have := mem_range.mp hd; omega)
      exact le_max_of_le_right (by linarith)
  · apply max_le
    · exact hZ_nonneg y (i + 1)
    · obtain ⟨d, hd, he⟩ := hZ_attained y i
      rcases Nat.lt_or_ge d n with hlt | hge
      · have := wsum_le_hZ y (i + 1) (d + 1) (by omega)
        rw [wsum_back_succ, he] at this
        exact this
      · have hdn : d = n := by omega
        rw [hdn, show ((n : ℕ) : Fin n) = 0 by simp, sub_zero, wsum_full] at he
        have h0 := hZ_nonneg y i
        omega

/-- S1b. One step of the height: up on an element, down (clipped at 0) off it. -/
theorem hY_succ (y : Finset (Fin n)) (hy : 2 * y.card < n) (p : Fin n) :
    hY y (p + 1) = if p ∈ y then hY y p + 1 else hY y p - 1 := by
  have h := hZ_succ y hy p
  have h0 := hZ_nonneg y p
  unfold hY
  rw [h]
  unfold sgn
  split_ifs <;> omega

/-- Suffix sums: a window ending before `p`, extended by one step on its left. -/
theorem wsum_back_left (y : Finset (Fin n)) (p : Fin n) (e : ℕ) :
    wsum y (p - ((e + 1 : ℕ) : Fin n)) (e + 1) =
      sgn y (p - ((e + 1 : ℕ) : Fin n)) + wsum y (p - (e : Fin n)) e := by
  rw [show e + 1 = 1 + e by omega, wsum_add]
  simp only [wsum, range_one, sum_singleton, Nat.cast_zero, add_zero]
  congr 2
  push_cast; ring

/-- S1a. A non-element of `y` is matched iff the height before it is positive. -/
theorem mem_fac_iff_hY_pos (y : Finset (Fin n)) (hy : 2 * y.card < n) (p : Fin n)
    (hp : p ∉ y) : p ∈ fac y ↔ 0 < hY y p := by
  classical
  constructor
  · intro hf
    simp only [fac, mem_image] at hf
    obtain ⟨i, hi, rfl⟩ := hf
    obtain ⟨r2, rlt, r0, -⟩ := ret_spec y hy i hi
    have hlast := wsum_succ y i (ret y i - 1)
    rw [show ret y i - 1 + 1 = ret y i by omega, r0] at hlast
    have hm : i + ((ret y i - 1 : ℕ) : Fin n) = mate y i := rfl
    have hnot := mate_not_mem y hy i hi
    rw [hm] at hlast
    simp only [sgn, hnot, if_false] at hlast
    have hstart : mate y i - ((ret y i - 1 : ℕ) : Fin n) = i := by
      rw [← hm]; ring
    have := wsum_le_hZ y (mate y i) (ret y i - 1) (by omega)
    rw [hstart] at this
    unfold hY
    omega
  · intro hpos
    obtain ⟨d, hd, he⟩ := hZ_attained y p
    have hex : ∃ e : ℕ, 1 ≤ wsum y (p - (e : Fin n)) e := ⟨d, by unfold hY at hpos; omega⟩
    obtain ⟨e, he1, hlt⟩ : ∃ e : ℕ, 1 ≤ wsum y (p - (e : Fin n)) e ∧
        ∀ t < e, wsum y (p - (t : Fin n)) t ≤ 0 :=
      ⟨Nat.find hex, Nat.find_spec hex, fun t ht => by have := Nat.find_min hex ht; omega⟩
    rcases e with _ | e'
    · simp [wsum_zero] at he1
    have hstep := wsum_back_left y p e'
    have hprev := hlt e' (by omega)
    have hsg := sgn_cases y (p - ((e' + 1 : ℕ) : Fin n))
    set i := p - ((e' + 1 : ℕ) : Fin n) with hidef
    have hval : wsum y (p - (e' : Fin n)) e' = 0 ∧ sgn y i = 1 := by
      rcases hsg with h | h <;> constructor <;> omega
    have hi : i ∈ y := by
      have := hval.2
      unfold sgn at this
      split_ifs at this with h
      exact h
    -- the window from `i` of length `e'+2` is the first balanced one
    have hw : ∀ t, t ≤ e' + 1 → wsum y i t = 1 - wsum y (i + (t : Fin n)) (e' + 1 - t) := by
      intro t ht
      have := wsum_add y i t (e' + 1 - t)
      rw [show t + (e' + 1 - t) = e' + 1 by omega] at this
      have h1 : wsum y i (e' + 1) = 1 := by
        rw [hstep, hval.2, hval.1]; norm_num
      omega
    have hsuf : ∀ t, 1 ≤ t → t ≤ e' + 1 →
        wsum y (i + (t : Fin n)) (e' + 1 - t) = wsum y (p - ((e' + 1 - t : ℕ) : Fin n)) (e' + 1 - t) := by
      intro t _ ht
      congr 1
      rw [hidef]
      have : ((e' + 1 : ℕ) : Fin n) = ((e' + 1 - t : ℕ) : Fin n) + (t : Fin n) := by
        rw [← Nat.cast_add]; congr 1; omega
      rw [this]; ring
    have hret : ret y i = e' + 2 := by
      apply ret_eq_of y i (e' + 2) (by omega)
      · rw [wsum_succ, hw (e' + 1) le_rfl]
        simp only [Nat.sub_self, wsum_zero, sub_zero]
        have : i + ((e' + 1 : ℕ) : Fin n) = p := by rw [hidef]; ring
        rw [this]
        simp [sgn, hp]
      · intro t h1 h2
        have := hw t (by omega)
        rw [hsuf t h1 (by omega)] at this
        have := hlt (e' + 1 - t) (by omega)
        omega
    simp only [fac, mem_image]
    refine ⟨i, hi, ?_⟩
    simp only [mate, hret]
    rw [hidef]
    push_cast
    ring

end MMN.N8Step
