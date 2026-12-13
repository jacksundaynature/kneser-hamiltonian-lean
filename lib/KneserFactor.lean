import Mathlib

/-!
# The cycle factor of Merino–Mütze–Namrata (arXiv:2212.03918, Section 2), first part

`x : Finset (Fin n)` with `2 * x.card < n`. Reading positions cyclically, every element `i ∈ x`
(an opening bracket) is matched to the end of the shortest window starting at `i` with as many
elements of `x` as non-elements. `f x` is the set of matched non-elements. Here: `f x` is a
`k`-set disjoint from `x`.
-/

namespace KneserFactor

open Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- `+1` on `x`, `-1` off `x`. -/
def sgn (x : Finset (Fin n)) (p : Fin n) : ℤ := if p ∈ x then 1 else -1

/-- Window sum of length `d` starting at `i`. -/
def wsum (x : Finset (Fin n)) (i : Fin n) (d : ℕ) : ℤ :=
  ∑ e ∈ range d, sgn x (i + (e : Fin n))

theorem sgn_cases (x : Finset (Fin n)) (p : Fin n) : sgn x p = 1 ∨ sgn x p = -1 := by
  unfold sgn; split_ifs <;> simp

theorem wsum_zero (x : Finset (Fin n)) (i : Fin n) : wsum x i 0 = 0 := by simp [wsum]

theorem wsum_succ (x : Finset (Fin n)) (i : Fin n) (d : ℕ) :
    wsum x i (d + 1) = wsum x i d + sgn x (i + (d : Fin n)) := by
  simp [wsum, sum_range_succ]

theorem wsum_add (x : Finset (Fin n)) (i : Fin n) (a b : ℕ) :
    wsum x i (a + b) = wsum x i a + wsum x (i + (a : Fin n)) b := by
  simp only [wsum, sum_range_add, Nat.cast_add, add_assoc]

theorem wsum_one (x : Finset (Fin n)) (i : Fin n) (hi : i ∈ x) : wsum x i 1 = 1 := by
  simp [wsum, sgn, hi]

/-- A full turn: `2 |x| - n`. -/
theorem wsum_full (x : Finset (Fin n)) (i : Fin n) :
    wsum x i n = 2 * (x.card : ℤ) - n := by
  have hbij : ∑ e ∈ range n, sgn x (i + (e : Fin n)) = ∑ p : Fin n, sgn x p := by
    refine Finset.sum_bij (fun e _ => i + (e : Fin n)) (by simp) ?_ ?_ (by simp)
    · intro a ha b hb hab
      have h := add_left_cancel hab
      have := congrArg Fin.val h
      simp only [Fin.val_natCast] at this
      rwa [Nat.mod_eq_of_lt (mem_range.mp ha), Nat.mod_eq_of_lt (mem_range.mp hb)] at this
    · intro p _
      refine ⟨(p - i).val, mem_range.mpr (p - i).isLt, ?_⟩
      simp
  rw [wsum, hbij]
  simp only [sgn]
  rw [Finset.sum_ite]
  simp only [sum_const, smul_eq_mul, mul_one, mul_neg]
  have h1 : (univ.filter fun p : Fin n => p ∈ x) = x := by ext; simp
  have h2 : (univ.filter fun p : Fin n => p ∉ x).card = n - x.card := by
    rw [filter_not, h1, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  rw [h1, h2]
  have : x.card ≤ n := by simpa using card_le_univ x
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  rw [Nat.cast_sub this]
  ring

/-- Steps of the window sum are `±1`. -/
theorem wsum_step (x : Finset (Fin n)) (i : Fin n) (d : ℕ) :
    wsum x i (d + 1) = wsum x i d + 1 ∨ wsum x i (d + 1) = wsum x i d - 1 := by
  rw [wsum_succ]; rcases sgn_cases x (i + (d : Fin n)) with h | h <;> simp [h, sub_eq_add_neg]

/-- Discrete intermediate value theorem for `±1` steps. -/
theorem exists_zero_of_pos_neg (g : ℕ → ℤ) (hg : ∀ d, g (d + 1) = g d + 1 ∨ g (d + 1) = g d - 1)
    (a b : ℕ) (hab : a ≤ b) (ha : 0 < g a) (hb : g b < 0) : ∃ c, a < c ∧ c < b ∧ g c = 0 := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    rcases lt_trichotomy (g b) 0 with h | h | h
    · obtain ⟨c, h1, h2, h3⟩ := ih h; exact ⟨c, h1, by omega, h3⟩
    · refine ⟨b, ?_, by omega, h⟩
      rcases Nat.eq_or_lt_of_le hab with e | e
      · subst e; omega
      · exact e
    · rcases hg b with e | e <;> omega

variable (x : Finset (Fin n))

/-- The length of the shortest balanced window starting at `i` (0 if none). -/
noncomputable def ret (i : Fin n) : ℕ := by
  classical
  exact if h : ∃ d, 1 ≤ d ∧ wsum x i d = 0 then Nat.find h else 0

theorem exists_ret (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) :
    ∃ d, 1 ≤ d ∧ wsum x i d = 0 := by
  obtain ⟨c, h1, -, h3⟩ := exists_zero_of_pos_neg (wsum x i) (wsum_step x i) 1 n
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) (by rw [wsum_one x i hi]; norm_num)
    (by rw [wsum_full]; omega)
  exact ⟨c, by omega, h3⟩

theorem ret_spec (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) :
    2 ≤ ret x i ∧ ret x i < n ∧ wsum x i (ret x i) = 0 ∧
      ∀ d, 1 ≤ d → d < ret x i → 0 < wsum x i d := by
  classical
  have hex := exists_ret x hx i hi
  have hr : ret x i = Nat.find hex := by simp [ret, hex]
  have hspec := Nat.find_spec hex
  have hmin : ∀ d, 1 ≤ d → d < Nat.find hex → wsum x i d ≠ 0 := fun d h1 h2 h3 =>
    Nat.find_min hex h2 ⟨h1, h3⟩
  rw [hr]
  have h1 : wsum x i 1 = 1 := wsum_one x i hi
  have hge2 : 2 ≤ Nat.find hex := by
    rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · have : Nat.find hex = 1 := by omega
      rw [this] at hspec; rw [h1] at hspec; simp at hspec
    · exact h
  have hpos : ∀ d, 1 ≤ d → d < Nat.find hex → 0 < wsum x i d := by
    intro d hd1 hd2
    induction d, hd1 using Nat.le_induction with
    | base => rw [h1]; norm_num
    | succ d hd ih =>
      have := ih (by omega)
      have hne := hmin (d + 1) (by omega) hd2
      rcases wsum_step x i d with e | e <;> omega
  refine ⟨hge2, ?_, hspec.2, hpos⟩
  by_contra hcon
  simp only [not_lt] at hcon
  have := hpos n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
  rcases Nat.eq_or_lt_of_le hcon with e | e
  · rw [← e, wsum_full] at hspec; omega
  · have := this e; rw [wsum_full] at this; omega

/-- The mate of an opening bracket `i ∈ x`. -/
noncomputable def mate (i : Fin n) : Fin n := i + ((ret x i - 1 : ℕ) : Fin n)

/-- The matched non-elements: the next vertex of the cycle factor. -/
noncomputable def fac : Finset (Fin n) := by
  classical
  exact x.image (mate x)

theorem mate_not_mem (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) : mate x i ∉ x := by
  obtain ⟨h2, -, h0, hpos⟩ := ret_spec x hx i hi
  have hp := hpos (ret x i - 1) (by omega) (by omega)
  have hs := wsum_succ x i (ret x i - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ ret x i), h0] at hs
  intro hm
  have : sgn x (i + ((ret x i - 1 : ℕ) : Fin n)) = 1 := by simp [sgn, mate] at hm ⊢; exact hm
  omega

theorem mate_injOn (hx : 2 * x.card < n) : Set.InjOn (mate x) x := by
  intro i hi i' hi' h
  obtain ⟨a2, alt, a0, apos⟩ := ret_spec x hx i hi
  obtain ⟨b2, blt, b0, bpos⟩ := ret_spec x hx i' hi'
  simp only [mate] at h
  -- reduce to the case ret i' < ret i
  have key : ∀ (i i' : Fin n) (hi : i ∈ x) (hi' : i' ∈ x),
      i + ((ret x i - 1 : ℕ) : Fin n) = i' + ((ret x i' - 1 : ℕ) : Fin n) →
      ret x i' < ret x i → False := by
    intro i i' hi hi' h hlt
    obtain ⟨a2, alt, a0, apos⟩ := ret_spec x hx i hi
    obtain ⟨b2, blt, b0, bpos⟩ := ret_spec x hx i' hi'
    set D := ret x i
    set D' := ret x i'
    have hcast : ((D - 1 : ℕ) : Fin n) = ((D - D' : ℕ) : Fin n) + ((D' - 1 : ℕ) : Fin n) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [hcast, ← add_assoc] at h
    have hi'eq : i' = i + ((D - D' : ℕ) : Fin n) := (add_right_cancel h).symm
    have hsplit := wsum_add x i (D - D') D'
    rw [Nat.sub_add_cancel hlt.le, ← hi'eq, a0, b0] at hsplit
    have := apos (D - D') (by omega) (by omega)
    omega
  rcases lt_trichotomy (ret x i) (ret x i') with hl | he | hl
  · exact (key i' i hi' hi h.symm hl).elim
  · rw [he] at h; exact add_right_cancel h
  · exact (key i i' hi hi' h hl).elim

theorem card_fac (hx : 2 * x.card < n) : (fac x).card = x.card := by
  classical
  simp only [fac]
  exact card_image_of_injOn (mate_injOn x hx)

theorem disjoint_fac (hx : 2 * x.card < n) : Disjoint x (fac x) := by
  classical
  rw [disjoint_right]
  intro j hj
  simp only [fac, mem_image] at hj
  obtain ⟨i, hi, rfl⟩ := hj
  exact mate_not_mem x hx i hi


theorem ret_eq_of (i : Fin n) (d : ℕ) (hd : 1 ≤ d) (h0 : wsum x i d = 0)
    (hpos : ∀ t, 1 ≤ t → t < d → wsum x i t ≠ 0) : ret x i = d := by
  classical
  have hex : ∃ d, 1 ≤ d ∧ wsum x i d = 0 := ⟨d, hd, h0⟩
  have hr : ret x i = Nat.find hex := by simp [ret, hex]
  rw [hr, Nat.find_eq_iff]
  exact ⟨⟨hd, h0⟩, fun t ht ⟨h1, h2⟩ => hpos t h1 ht h2⟩

/-- Inside a minimal balanced window every non-element is matched. -/
theorem mem_fac_of_window (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) (e : ℕ)
    (he : e < ret x i) (hp : i + (e : Fin n) ∉ x) : i + (e : Fin n) ∈ fac x := by
  classical
  obtain ⟨r2, rlt, r0, rpos⟩ := ret_spec x hx i hi
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; simp at hp; exact (hp hi).elim
    · exact h
  have hwe : 0 < wsum x i e := rpos e he1 he
  have hstep : wsum x i (e + 1) = wsum x i e - 1 := by
    rw [wsum_succ]; simp [sgn, hp]; ring
  set h := wsum x i (e + 1) with hh
  have hS : ((range (e + 1)).filter fun t => wsum x i t = h).Nonempty := by
    rcases eq_or_lt_of_le (show (0 : ℤ) ≤ h by omega) with h0 | h0
    · exact ⟨0, by simp [wsum_zero, ← h0]⟩
    · obtain ⟨c, -, hc2, hc3⟩ := exists_zero_of_pos_neg (fun t => h - wsum x i t)
        (fun t => by rcases wsum_step x i t with q | q <;> simp only [q] <;> omega) 0 e
        (Nat.zero_le _) (by simp [wsum_zero]; omega) (by simp; omega)
      exact ⟨c, by simp; constructor <;> omega⟩
  set e' := ((range (e + 1)).filter fun t => wsum x i t = h).max' hS with he'
  have he'mem := max'_mem _ hS
  rw [← he', mem_filter, mem_range] at he'mem
  have he'max : ∀ t, t ≤ e → wsum x i t = h → t ≤ e' := fun t ht1 ht2 =>
    le_max' _ t (by simp; exact ⟨by omega, ht2⟩)
  have he'lt : e' < e := by
    rcases Nat.lt_or_ge e' e with q | q
    · exact q
    · have : e' = e := by omega
      rw [this] at he'mem; omega
  -- after e' the window sum stays above h
  have habove : ∀ t, e' < t → t ≤ e → h < wsum x i t := by
    intro t ht1 ht2
    by_contra hcon
    simp only [not_lt] at hcon
    rcases eq_or_lt_of_le hcon with q | q
    · have := he'max t ht2 q; omega
    · obtain ⟨c, hc1, hc2, hc3⟩ := exists_zero_of_pos_neg (fun s => h - wsum x i s)
        (fun s => by rcases wsum_step x i s with q | q <;> rw [q] <;> omega) t e ht2
        (by omega) (by omega)
      have := he'max c (by omega) (by omega)
      omega
  have hsplit : ∀ t, wsum x i (e' + t) = h + wsum x (i + (e' : Fin n)) t := by
    intro t; rw [wsum_add, he'mem.2]
  have hq : i + (e' : Fin n) ∈ x := by
    have h1 := habove (e' + 1) (by omega) (by omega)
    have h2 := wsum_succ x i e'
    rw [he'mem.2] at h2
    by_contra hc
    have : sgn x (i + (e' : Fin n)) = -1 := by simp [sgn, hc]
    omega
  have hret : ret x (i + (e' : Fin n)) = e + 1 - e' := by
    apply ret_eq_of x _ _ (by omega)
    · have := hsplit (e + 1 - e'); rw [Nat.add_sub_cancel' (by omega)] at this; omega
    · intro t ht1 ht2
      have := hsplit t
      have := habove (e' + t) (by omega) (by omega)
      omega
  simp only [fac, mem_image]
  refine ⟨i + (e' : Fin n), hq, ?_⟩
  simp only [mate, hret, add_assoc, ← Nat.cast_add]
  congr 2; omega


/-- Inside a minimal window, `fac x` is the complement of `x`. -/
theorem mem_fac_iff_window (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) (e : ℕ)
    (he : e < ret x i) : i + (e : Fin n) ∈ fac x ↔ i + (e : Fin n) ∉ x := by
  constructor
  · intro h hm; exact Finset.disjoint_left.mp (disjoint_fac x hx) hm h
  · exact mem_fac_of_window x hx i hi e he

/-- Backward window sums. -/
def bsum (y : Finset (Fin n)) (j : Fin n) (d : ℕ) : ℤ :=
  ∑ e ∈ range d, sgn y (j - (e : Fin n))

/-- Length of the shortest balanced window ending at `j`. -/
noncomputable def rret (y : Finset (Fin n)) (j : Fin n) : ℕ := by
  classical
  exact if h : ∃ d, 1 ≤ d ∧ bsum y j d = 0 then Nat.find h else 0

/-- The backward mate. -/
noncomputable def rmate (y : Finset (Fin n)) (j : Fin n) : Fin n :=
  j - ((rret y j - 1 : ℕ) : Fin n)

theorem rmate_mate (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) :
    rmate (fac x) (mate x i) = i := by
  classical
  obtain ⟨r2, rlt, r0, rpos⟩ := ret_spec x hx i hi
  set D := ret x i with hD
  have hb : ∀ d, d ≤ D → bsum (fac x) (mate x i) d = wsum x i (D - d) := by
    intro d hd
    induction d with
    | zero => simp [bsum, r0]
    | succ d ih =>
      have ih := ih (by omega)
      have hpos : (mate x i) - (d : Fin n) = i + ((D - 1 - d : ℕ) : Fin n) := by
        simp only [mate, ← hD]
        rw [sub_eq_iff_eq_add, add_assoc, ← Nat.cast_add]
        congr 2; omega
      have hc := mem_fac_iff_window x hx i hi (D - 1 - d) (by omega)
      have hw := wsum_succ x i (D - 1 - d)
      rw [show D - 1 - d + 1 = D - d by omega] at hw
      rw [bsum, sum_range_succ, ← bsum, ih, hpos, show D - (d + 1) = D - 1 - d by omega]
      set p := i + ((D - 1 - d : ℕ) : Fin n)
      by_cases hm : p ∈ x
      · have : p ∉ fac x := fun h => (hc.mp h) hm
        rw [show sgn x p = 1 from if_pos hm] at hw
        rw [show sgn (fac x) p = -1 from if_neg this]; omega
      · have : p ∈ fac x := hc.mpr hm
        rw [show sgn x p = -1 from if_neg hm] at hw
        rw [show sgn (fac x) p = 1 from if_pos this]; omega
  have hex : ∃ d, 1 ≤ d ∧ bsum (fac x) (mate x i) d = 0 := ⟨D, by omega, by rw [hb D le_rfl]; simp [wsum_zero]⟩
  have hr : rret (fac x) (mate x i) = D := by
    simp only [rret, hex, dif_pos]
    rw [Nat.find_eq_iff]
    refine ⟨⟨by omega, by rw [hb D le_rfl]; simp [wsum_zero]⟩, ?_⟩
    intro t ht ⟨h1, h2⟩
    rw [hb t (by omega)] at h2
    have := rpos (D - t) (by omega) (by omega)
    omega
  unfold rmate; rw [hr]; unfold mate; rw [← hD]
  exact add_sub_cancel_right _ _

/-- The cycle-factor map is injective on `k`-sets with `2k < n`. -/
theorem fac_inj {x x' : Finset (Fin n)} (hx : 2 * x.card < n) (hx' : 2 * x'.card < n)
    (h : fac x = fac x') : x = x' := by
  classical
  have key : ∀ z : Finset (Fin n), 2 * z.card < n → z = (fac z).image (rmate (fac z)) := by
    intro z hz
    ext i
    simp only [mem_image]
    constructor
    · intro hi
      exact ⟨mate z i, by simp only [fac, mem_image]; exact ⟨i, hi, rfl⟩, rmate_mate z hz i hi⟩
    · rintro ⟨j, hj, rfl⟩
      simp only [fac, mem_image] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      rw [rmate_mate z hz i hi]; exact hi
  rw [key x hx, key x' hx', h]


/-- The kneser graph (local copy of the statement's definition). -/
def kneser (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1

/-- The cycle factor of `K(n, k)`, `2k < n`, as a permutation moving every vertex to a neighbour. -/
theorem exists_factor (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k < n) :
    ∃ σ : Equiv.Perm {s : Finset (Fin n) // s.card = k},
      (∀ s, (σ s).1 = fac s.1) ∧ ∀ s, (kneser n k).Adj s (σ s) := by
  let F : {s : Finset (Fin n) // s.card = k} → {s : Finset (Fin n) // s.card = k} :=
    fun s => ⟨fac s.1, by rw [card_fac s.1 (by rw [s.2]; exact hn), s.2]⟩
  have hF : Function.Injective F := fun s t h =>
    Subtype.ext (fac_inj (by rw [s.2]; exact hn) (by rw [t.2]; exact hn) (congrArg Subtype.val h))
  have hbij : Function.Bijective F := hF.bijective_of_finite
  refine ⟨Equiv.ofBijective F hbij, fun s => rfl, fun s => ?_⟩
  simp only [kneser, SimpleGraph.fromRel_adj]
  have hd : Disjoint s.1 (fac s.1) := disjoint_fac s.1 (by rw [s.2]; exact hn)
  refine ⟨fun h => ?_, Or.inl hd⟩
  have h' : s.1 = fac s.1 := congrArg Subtype.val h
  have : s.1 = ∅ := by
    rw [← h'] at hd; exact disjoint_self.mp hd
  have := s.2; rw [‹s.1 = ∅›] at this; simp at this; omega

end KneserFactor
