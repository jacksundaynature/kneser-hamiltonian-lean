import MMNGliderAll
namespace MMN.N8Step
open KneserFactor KneserW MMN.Glider Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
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
def hZ (y : Finset (Fin n)) (i : Fin n) : ℤ :=
  (range (n + 1)).sup' ⟨0, by simp⟩ (fun (d : ℕ) => wsum y (i - (d : Fin n)) d)
def hY (y : Finset (Fin n)) (i : Fin n) : ℕ := (hZ y i).toNat
theorem wsum_le_hZ (y : Finset (Fin n)) (i : Fin n) (d : ℕ) (hd : d ≤ n) :
    wsum y (i - (d : Fin n)) d ≤ hZ y i :=
  le_sup' (fun (d : ℕ) => wsum y (i - (d : Fin n)) d) (mem_range.mpr (by omega))
theorem hZ_nonneg (y : Finset (Fin n)) (i : Fin n) : 0 ≤ hZ y i := by
  simpa [wsum_zero] using wsum_le_hZ y i 0 (by omega)
theorem hZ_attained (y : Finset (Fin n)) (i : Fin n) :
    ∃ d, d ≤ n ∧ wsum y (i - (d : Fin n)) d = hZ y i := by
  obtain ⟨d, hd, he⟩ := exists_mem_eq_sup' (s := range (n + 1)) ⟨0, by simp⟩
    (fun (d : ℕ) => wsum y (i - (d : Fin n)) d)
  exact ⟨d, by grind, he.symm⟩
theorem wsum_back_succ (y : Finset (Fin n)) (i : Fin n) (d : ℕ) :
    wsum y (i + 1 - ((d + 1 : ℕ) : Fin n)) (d + 1) = wsum y (i - (d : Fin n)) d + sgn y i := by
  rw [show i + 1 - ((d + 1 : ℕ) : Fin n) = i - d by push_cast; ring, wsum_succ]
  congr 2
  ring
theorem hY_succ (y : Finset (Fin n)) (hy : 2 * y.card < n) (p : Fin n) :
    hY y (p + 1) = if p ∈ y then hY y p + 1 else hY y p - 1 := by
  have h : hZ y (p + 1) = max 0 (hZ y p + sgn y p) := by
    refine le_antisymm (sup'_le _ _ fun d hd => ?_) (max_le (hZ_nonneg _ _) ?_)
    · rcases d with _ | d
      · simp [wsum_zero]
      · rw [wsum_back_succ]
        have := wsum_le_hZ y p d (by grind)
        exact le_max_of_le_right (by linarith)
    · obtain ⟨d, hd, he⟩ := hZ_attained y p
      rcases Nat.lt_or_ge d n with hlt | hge
      · have := wsum_le_hZ y (p + 1) (d + 1) (by omega)
        rwa [wsum_back_succ, he] at this
      · rw [show d = n by omega, show ((n : ℕ) : Fin n) = 0 by simp, sub_zero, wsum_full] at he
        have := hZ_nonneg y p
        omega
  have h0 := hZ_nonneg y p
  unfold hY sgn at *
  rw [h]
  split_ifs <;> omega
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
    rw [hm] at hlast
    simp only [sgn, mate_not_mem y hy i hi, if_false] at hlast
    have := wsum_le_hZ y (mate y i) (ret y i - 1) (by omega)
    rw [show mate y i - ((ret y i - 1 : ℕ) : Fin n) = i by rw [← hm]; ring] at this
    unfold hY
    omega
  · intro hpos
    obtain ⟨d, hd, he⟩ := hZ_attained y p
    have hex : ∃ e : ℕ, 1 ≤ wsum y (p - (e : Fin n)) e := ⟨d, by unfold hY at hpos; omega⟩
    have hlt : ∀ t < Nat.find hex, wsum y (p - (t : Fin n)) t ≤ 0 :=
      fun t ht => by have := Nat.find_min hex ht; omega
    have he1 := Nat.find_spec hex
    generalize Nat.find hex = e at *
    rcases e with _ | e
    · simp [wsum_zero] at he1
    have hprev := hlt e (by omega)
    have hstep : wsum y (p - ((e + 1 : ℕ) : Fin n)) (e + 1) =
        sgn y (p - ((e + 1 : ℕ) : Fin n)) + wsum y (p - (e : Fin n)) e := by
      rw [show e + 1 = 1 + e by omega, wsum_add]
      simp only [wsum, range_one, sum_singleton, Nat.cast_zero, add_zero]
      congr 2
      push_cast; ring
    set i := p - ((e + 1 : ℕ) : Fin n) with hidef
    have hsg := sgn_cases y i
    have hi : i ∈ y := by
      by_contra h
      simp only [sgn, h, if_false] at hsg hstep
      omega
    have hw : ∀ t, 1 ≤ t → t ≤ e + 1 →
        wsum y i t = 1 - wsum y (p - ((e + 1 - t : ℕ) : Fin n)) (e + 1 - t) := by
      intro t _ ht
      have := wsum_add y i t (e + 1 - t)
      rw [show t + (e + 1 - t) = e + 1 by omega, show i + (t : Fin n) = p - ((e + 1 - t : ℕ) : Fin n) by
        rw [hidef, Nat.cast_sub ht]; ring] at this
      simp only [sgn, hi, if_true] at hstep
      omega
    have hret : ret y i = e + 2 := by
      apply ret_eq_of y i (e + 2) (by omega)
      · rw [wsum_succ, hw (e + 1) (by omega) le_rfl, show i + ((e + 1 : ℕ) : Fin n) = p by rw [hidef]; ring]
        simp [wsum_zero, sgn, hp]
      · intro t h1 h2
        have := hlt (e + 1 - t) (by omega)
        rw [hw t h1 (by omega)]
        omega
    simp only [fac, mem_image]
    exact ⟨i, hi, by simp only [mate, hret]; rw [hidef]; push_cast; ring⟩
end MMN.N8Step
