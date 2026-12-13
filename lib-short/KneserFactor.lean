import Mathlib
namespace KneserFactor
open Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
def sgn (x : Finset (Fin n)) (p : Fin n) : ℤ := if p ∈ x then 1 else -1
def wsum (x : Finset (Fin n)) (i : Fin n) (d : ℕ) : ℤ :=
  ∑ e ∈ range d, sgn x (i + (e : Fin n))
theorem sgn_cases (x : Finset (Fin n)) (p : Fin n) : sgn x p = 1 ∨ sgn x p = -1 := by unfold sgn; split_ifs <;> simp
theorem wsum_zero (x : Finset (Fin n)) (i : Fin n) : wsum x i 0 = 0 := by tauto
theorem wsum_succ (x : Finset (Fin n)) (i : Fin n) (d : ℕ) :
    wsum x i (d + 1) = wsum x i d + sgn x (i + (d : Fin n)) := by
  simp [wsum, sum_range_succ]
theorem wsum_add (x : Finset (Fin n)) (i : Fin n) (a b : ℕ) :
    wsum x i (a + b) = wsum x i a + wsum x (i + (a : Fin n)) b := by simp [wsum, sum_range_add, Nat.cast_add, add_assoc]
theorem wsum_one (x : Finset (Fin n)) (i : Fin n) (hi : i ∈ x) : wsum x i 1 = 1 := by simp [wsum, sgn, hi]
theorem wsum_full (x : Finset (Fin n)) (i : Fin n) :
    wsum x i n = 2 * (x.card : ℤ) - n := by
  have hbij : ∑ e ∈ range n, sgn x (i + (e : Fin n)) = ∑ p : Fin n, sgn x p := by
    rw [← Fin.sum_univ_eq_sum_range (fun e => sgn x (i + (e : Fin n)))]
    simpa using Equiv.sum_comp (Equiv.addLeft i) (sgn x)
  have : x.card ≤ n := by simpa using card_le_univ x
  rw [wsum, hbij]
  simp [sgn, Finset.sum_ite, filter_not, card_sdiff_of_subset, Nat.cast_sub this]
  ring
theorem wsum_step (x : Finset (Fin n)) (i : Fin n) (d : ℕ) :
    wsum x i (d + 1) = wsum x i d + 1 ∨ wsum x i (d + 1) = wsum x i d - 1 := by rw [wsum_succ]; rcases sgn_cases x (i + (d : Fin n)) with h | h <;> omega
theorem exists_zero_of_pos_neg (g : ℕ → ℤ) (hg : ∀ d, g (d + 1) = g d + 1 ∨ g (d + 1) = g d - 1)
    (a b : ℕ) (hab : a ≤ b) (ha : 0 < g a) (hb : g b < 0) : ∃ c, a < c ∧ c < b ∧ g c = 0 := by
  induction b, hab using Nat.le_induction <;> grind
variable (x : Finset (Fin n))
noncomputable def ret (i : Fin n) : ℕ := by
  classical
  exact if h : ∃ d, 1 ≤ d ∧ wsum x i d = 0 then Nat.find h else 0
theorem exists_ret (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) :
    ∃ d, 1 ≤ d ∧ wsum x i d = 0 := by
  obtain ⟨c, h1, -, h3⟩ := exists_zero_of_pos_neg (wsum x i) (wsum_step x i) 1 n
    (by have := NeZero.ne n; omega) (by rw [wsum_one x i hi]; norm_num)
    (by rw [wsum_full]; omega)
  grind
theorem ret_spec (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) :
    2 ≤ ret x i ∧ ret x i < n ∧ wsum x i (ret x i) = 0 ∧
      ∀ d, 1 ≤ d → d < ret x i → 0 < wsum x i d := by
  have hex := exists_ret x hx i hi
  have hr : ret x i = Nat.find hex := by simp [ret, hex]
  have h1 := wsum_one x i hi
  have hpos : ∀ d, 1 ≤ d → d < Nat.find hex → 0 < wsum x i d := by
    intro d hd1 hd2
    induction d, hd1 using Nat.le_induction with
    | base => omega
    | succ d hd ih =>
      have := Nat.find_min hex hd2
      rcases wsum_step x i d with e | e <;> simp at this <;> omega
  have := wsum_full x i
  grind
noncomputable def mate (i : Fin n) : Fin n := i + ((ret x i - 1 : ℕ) : Fin n)
noncomputable def fac : Finset (Fin n) := by
  classical
  exact x.image (mate x)
theorem mate_not_mem (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) : mate x i ∉ x := by
  obtain ⟨h2, -, h0, hpos⟩ := ret_spec x hx i hi
  have hs := wsum_succ x i (ret x i - 1)
  grind [sgn, mate]
theorem mate_injOn (hx : 2 * x.card < n) : Set.InjOn (mate x) x := by
  intro i hi i' hi' h
  simp only [mate] at h
  have key : ∀ i i', i ∈ x → i' ∈ x → i + ((ret x i - 1 : ℕ) : Fin n) = i' + ((ret x i' - 1 : ℕ) : Fin n) →
      ret x i' < ret x i → False := by
    intro i i' hi hi' h hlt
    obtain ⟨a2, alt, a0, apos⟩ := ret_spec x hx i hi
    obtain ⟨b2, blt, b0, bpos⟩ := ret_spec x hx i' hi'
    rw [show ret x i - 1 = ret x i - ret x i' + (ret x i' - 1) by omega, Nat.cast_add, ← add_assoc] at h
    have hsplit := wsum_add x i (ret x i - ret x i') (ret x i')
    rw [Nat.sub_add_cancel hlt.le, add_right_cancel h, a0, b0] at hsplit
    have := apos (ret x i - ret x i') (by omega) (by omega)
    omega
  grind
theorem card_fac (hx : 2 * x.card < n) : (fac x).card = x.card := card_image_of_injOn (mate_injOn x hx)
theorem disjoint_fac (hx : 2 * x.card < n) : Disjoint x (fac x) := disjoint_right.2 fun _ h => by obtain ⟨i, hi, rfl⟩ := mem_image.1 h; exact mate_not_mem x hx i hi
theorem ret_eq_of (i : Fin n) (d : ℕ) (hd : 1 ≤ d) (h0 : wsum x i d = 0)
    (hpos : ∀ t, 1 ≤ t → t < d → wsum x i t ≠ 0) : ret x i = d := by
  have hex : ∃ d, 1 ≤ d ∧ wsum x i d = 0 := ⟨d, hd, h0⟩
  simp_all [ret, hex, dif_pos, Nat.find_eq_iff]
theorem mem_fac_of_window (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) (e : ℕ)
    (he : e < ret x i) (hp : i + (e : Fin n) ∉ x) : i + (e : Fin n) ∈ fac x := by
  classical
  obtain ⟨r2, rlt, r0, rpos⟩ := ret_spec x hx i hi
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero fun h => by subst h; simp_all
  have hwe := rpos e he1 he
  have hstep : wsum x i (e + 1) = wsum x i e - 1 := by rw [wsum_succ]; simp [sgn, hp]; ring
  set h := wsum x i (e + 1)
  obtain ⟨c, hc, hc'⟩ : ∃ c ≤ e, wsum x i c = h := by
    rcases eq_or_lt_of_le (show (0 : ℤ) ≤ h by omega) with h0 | h0
    · exact ⟨0, by omega, by simp [wsum_zero, ← h0]⟩
    · obtain ⟨c, -, hc2, hc3⟩ := exists_zero_of_pos_neg (fun t => h - wsum x i t)
        (fun t => by rcases wsum_step x i t with q | q <;> simp only [q] <;> omega) 0 e
        (Nat.zero_le _) (by simp [wsum_zero]; omega) (by simp; omega)
      exact ⟨c, by omega, by omega⟩
  set e' := Nat.findGreatest (fun t => wsum x i t = h) e
  have he'mem : wsum x i e' = h := Nat.findGreatest_spec (P := fun t => wsum x i t = h) hc hc'
  have he'lt : e' < e := lt_of_le_of_ne (Nat.findGreatest_le e) fun q => by rw [q] at he'mem; omega
  have habove : ∀ t, e' < t → t ≤ e → h < wsum x i t := by
    intro t ht1 ht2
    by_contra hcon
    rcases eq_or_lt_of_le (not_lt.1 hcon) with q | q
    · have := Nat.le_findGreatest (P := fun t => wsum x i t = h) ht2 q; omega
    · obtain ⟨c, hc1, hc2, hc3⟩ := exists_zero_of_pos_neg (fun s => h - wsum x i s)
        (fun s => by rcases wsum_step x i s with q | q <;> rw [q] <;> omega) t e ht2 (by omega) (by omega)
      have := Nat.le_findGreatest (P := fun t => wsum x i t = h) (by omega : c ≤ e) (by omega)
      omega
  have hsplit : ∀ t, wsum x i (e' + t) = h + wsum x (i + (e' : Fin n)) t := fun t => by rw [wsum_add, he'mem]
  have hq : i + (e' : Fin n) ∈ x := by
    have h1 := habove (e' + 1) (by omega) (by omega)
    have h2 := wsum_succ x i e'
    by_contra hc
    simp [sgn, hc, he'mem] at h2; omega
  have hret : ret x (i + (e' : Fin n)) = e + 1 - e' := by
    apply ret_eq_of x _ _ (by omega)
    · have := hsplit (e + 1 - e'); rw [Nat.add_sub_cancel' (by omega)] at this; omega
    · intro t ht1 ht2
      have := hsplit t
      have := habove (e' + t) (by omega) (by omega)
      omega
  refine mem_image.2 ⟨_, hq, ?_⟩
  simp only [mate, hret, add_assoc, ← Nat.cast_add]
  congr 2; omega
theorem mem_fac_iff_window (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) (e : ℕ)
    (he : e < ret x i) : i + (e : Fin n) ∈ fac x ↔ i + (e : Fin n) ∉ x := ⟨fun h hm => disjoint_left.mp (disjoint_fac x hx) hm h, mem_fac_of_window x hx i hi e he⟩
def bsum (y : Finset (Fin n)) (j : Fin n) (d : ℕ) : ℤ :=
  ∑ e ∈ range d, sgn y (j - (e : Fin n))
noncomputable def rret (y : Finset (Fin n)) (j : Fin n) : ℕ := by
  classical
  exact if h : ∃ d, 1 ≤ d ∧ bsum y j d = 0 then Nat.find h else 0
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
      have hpos : (mate x i) - (d : Fin n) = i + ((D - 1 - d : ℕ) : Fin n) := by
        rw [mate, ← hD, sub_eq_iff_eq_add, add_assoc, ← Nat.cast_add]
        congr 2; omega
      have hc := mem_fac_iff_window x hx i hi (D - 1 - d) (by omega)
      have hw := wsum_succ x i (D - 1 - d)
      rw [show D - 1 - d + 1 = D - d by omega] at hw
      rw [bsum, sum_range_succ, ← bsum, ih (by omega), hpos, show D - (d + 1) = D - 1 - d by omega]
      by_cases hm : i + ((D - 1 - d : ℕ) : Fin n) ∈ x <;> simp_all [sgn] <;> omega
  have hex : ∃ d, 1 ≤ d ∧ bsum (fac x) (mate x i) d = 0 := ⟨D, by omega, by simp [hb D le_rfl, wsum_zero]⟩
  have hr : rret (fac x) (mate x i) = D := by
    simp only [rret, hex, dif_pos, Nat.find_eq_iff]
    refine ⟨⟨by omega, by simp [hb D le_rfl, wsum_zero]⟩, fun t ht ⟨h1, h2⟩ => ?_⟩
    rw [hb t (by omega)] at h2
    have := rpos (D - t) (by omega) (by omega)
    omega
  unfold rmate; rw [hr]; unfold mate; rw [← hD]
  exact add_sub_cancel_right _ _
theorem fac_inj {x x' : Finset (Fin n)} (hx : 2 * x.card < n) (hx' : 2 * x'.card < n)
    (h : fac x = fac x') : x = x' := by
  have key : ∀ z : Finset (Fin n), 2 * z.card < n → z = (fac z).image (rmate (fac z)) := fun z hz => by
    ext i
    refine ⟨fun hi => mem_image.2 ⟨mate z i, mem_image.2 ⟨i, hi, rfl⟩, rmate_mate z hz i hi⟩, fun h => ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.1 h
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    rwa [rmate_mate z hz i hi]
  grind
def kneser (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1
theorem exists_factor (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k < n) :
    ∃ σ : Equiv.Perm {s : Finset (Fin n) // s.card = k},
      (∀ s, (σ s).1 = fac s.1) ∧ ∀ s, (kneser n k).Adj s (σ s) := by
  let F : {s : Finset (Fin n) // s.card = k} → {s : Finset (Fin n) // s.card = k} :=
    fun s => ⟨fac s.1, by rw [card_fac s.1 (by omega), s.2]⟩
  have hF : Function.Injective F := fun s t h =>
    Subtype.ext (fac_inj (by omega) (by omega) (congrArg Subtype.val h))
  refine ⟨Equiv.ofBijective F hF.bijective_of_finite, fun s => rfl, fun s => ?_⟩
  have hd : Disjoint s.1 (fac s.1) := disjoint_fac s.1 (by omega)
  grind [kneser, SimpleGraph.fromRel_adj]
end KneserFactor
