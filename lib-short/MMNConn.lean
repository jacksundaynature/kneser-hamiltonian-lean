import MMNCut2
namespace MMN
open Finset KneserFactor KneserW Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem xU_cons (D : List Bool) (Ds : List (List Bool)) : xU (D :: Ds) = false :: (D ++ xU Ds) := rfl
theorem ht_xU : ∀ Ds : List (List Bool), (∀ D ∈ Ds, IsDyck D) → ht (xU Ds) = -(Ds.length : ℤ)
  | [], _ => by simp [xU]
  | D :: Ds, h => by
    simp [xU_cons, ht_append, (h D (by simp)).1, ht_xU Ds (fun E hE => h E (by simp [hE]))]
theorem ht_take_xU : ∀ Ds : List (List Bool), (∀ D ∈ Ds, IsDyck D) → ∀ o,
    ht (xU Ds) ≤ ht ((xU Ds).take o)
  | [], _, o => by simp [xU]
  | D :: Ds, h, o => by
    have hD := h D (by simp)
    have hDs : ∀ E ∈ Ds, IsDyck E := fun E hE => h E (by simp [hE])
    have := ht_xU Ds hDs
    rcases o with _ | o
    · simp [xU_cons, ht_append, hD.1, this]
    · have := hD.2 o
      have := ht_take_xU Ds hDs (o - D.length)
      simp [xU_cons, ht_append, hD.1, List.take_append]
      linarith
theorem ht_drop_xU (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (o : ℕ) :
    ht ((xU Ds).drop o) ≤ 0 := by
  have h := ht_append ((xU Ds).take o) ((xU Ds).drop o)
  rw [List.take_append_drop] at h
  linarith [ht_take_xU Ds hD o]
theorem wsum_eq_ht (y : Finset (Fin n)) (c : Fin n) (o : ℕ) : ∀ d, o + d ≤ n →
    wsum y (c + (o : Fin n)) d = ht ((((word y).rotate c.val).drop o).take d)
  | 0, _ => by simp [wsum_zero]
  | d + 1, h => by
    rw [wsum_succ, wsum_eq_ht y c o d (by omega), List.take_succ, ht_append, List.getElem?_drop,
      word_rotate, List.getElem?_ofFn]
    simp only [show o + d < n by omega, dite_true, Option.toList_some, ht_cons, ht_nil, add_zero, sgn]
    rw [show c + (o : Fin n) + (d : Fin n) = c + (((o + d : ℕ) : Fin n)) by push_cast; ring]
    split_ifs <;> simp_all
theorem unmatched_of_cut (y : Finset (Fin n)) (hy : 2 * y.card < n) (c : Fin n)
    (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D)
    (hcut : (word y).rotate c.val = xU Ds) : c ∉ y ∧ c ∉ fac y := by
  have hcy : c ∉ y := by
    have h := congrArg (fun l => l[0]?) hcut
    obtain ⟨D, Ds', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [word_rotate, List.getElem?_ofFn, xU_cons] at h
    simpa [Nat.pos_of_ne_zero (NeZero.ne n)] using h
  refine ⟨hcy, fun hcf => ?_⟩
  obtain ⟨i, hi, hmi⟩ : ∃ i ∈ y, mate y i = c := by simpa [fac] using hcf
  obtain ⟨h2, hlt, h0, -⟩ := ret_spec y hy i hi
  have hmi' : i + ((ret y i - 1 : ℕ) : Fin n) = c := hmi
  have hs := wsum_succ y i (ret y i - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ ret y i), h0, sgn, hmi', if_neg hcy] at hs
  have hic : c + ((n - (ret y i - 1) : ℕ) : Fin n) = i := by
    rw [← hmi', add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega), Fin.natCast_self, add_zero]
  have hw := wsum_eq_ht y c (n - (ret y i - 1)) (ret y i - 1) (by omega)
  rw [hic, List.take_of_length_le (by simp [word]; omega), hcut] at hw
  linarith [ht_drop_xU Ds hD (n - (ret y i - 1))]
def bq (s : ℕ) (D : List Bool) : ℕ := (r10^[s] D).count true
theorem iterate_r10_nil : ∀ s, r10^[s] [] = [] := Function.iterate_fixed r10_nil
theorem dyck_sep {D : List Bool} (hD : IsDyck D) (E : List Bool) : Sep D E := by
  left
  rcases eq_or_ne D [] with rfl | hne
  · simp
  · obtain ⟨m, rfl⟩ := hD.shape hne
    grind
theorem dyck_append {D E : List Bool} (hD : IsDyck D) (hE : IsDyck E) : IsDyck (D ++ E) := by
  refine ⟨by simp [ht_append, hD.1, hE.1], fun i => ?_⟩
  rw [List.take_append, ht_append]
  have := hD.2 i
  have := hE.2 (i - D.length)
  grind
theorem iterate_r10_append {D E : List Bool} (hD : IsDyck D) (hE : IsDyck E) :
    ∀ s, r10^[s] (D ++ E) = r10^[s] D ++ r10^[s] E
  | 0 => rfl
  | s + 1 => by
    simp only [Function.iterate_succ_apply', iterate_r10_append hD hE s,
      r10_append _ _ (dyck_sep (hD.iterate_r10 s) _)]
theorem bq_append {D E : List Bool} (hD : IsDyck D) (hE : IsDyck E) (s : ℕ) :
    bq s (D ++ E) = bq s D + bq s E := by
  simp [bq, iterate_r10_append hD hE s, List.count_append]
theorem r10_hill {u : List Bool} (hu : IsDyck u) (hne : u ≠ []) :
    r10 (true :: (u ++ [false])) = true :: (r10 u ++ [false]) := by
  obtain ⟨m, hm⟩ := hu.shape hne
  rw [hm] at hu ⊢
  simpa using r10_append _ [false] (dyck_sep hu _)
def hillOn (u : List Bool) (s : ℕ) : Prop := s = 0 ∨ r10^[s - 1] u ≠ []
instance (u : List Bool) (s : ℕ) : Decidable (hillOn u s) := by unfold hillOn; infer_instance
theorem hillOn_of_ne {u : List Bool} {s : ℕ} (h : r10^[s] u ≠ []) : hillOn u s := by
  rcases s with _ | s
  · tauto
  · exact .inr fun h0 => h (by simp_all [Function.iterate_succ_apply'])
theorem iterate_hill {u : List Bool} (hu : IsDyck u) : ∀ s, hillOn u s →
    r10^[s] (true :: (u ++ [false])) = true :: (r10^[s] u ++ [false])
  | 0, _ => rfl
  | s + 1, h => by
    have h' : r10^[s] u ≠ [] := by simpa using h.resolve_left (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_hill hu s (hillOn_of_ne h'), r10_hill (hu.iterate_r10 s) h']
theorem iterate_hill_off {u : List Bool} (hu : IsDyck u) :
    ∀ s, r10^[s] u = [] → r10^[s + 1] (true :: (u ++ [false])) = []
  | 0, h => by simp_all
  | s + 1, h => by
    by_cases h' : r10^[s] u = []
    · rw [Function.iterate_succ_apply', iterate_hill_off hu s h', r10_nil]
    · rw [Function.iterate_succ_apply', iterate_hill hu (s + 1) (.inr (by simpa using h')), h]
      simp
theorem bq_hill {u : List Bool} (hu : IsDyck u) (s : ℕ) :
    bq s (true :: (u ++ [false])) = bq s u + if hillOn u s then 1 else 0 := by
  by_cases hc : hillOn u s
  · simp [bq, iterate_hill hu s hc, hc, List.count_append]
  · obtain ⟨hs, h0⟩ : s ≠ 0 ∧ r10^[s-1] u = [] := by simpa [hillOn] using hc
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
    simp_all [bq, iterate_hill_off hu s' h0, Function.iterate_succ_apply']
end MMN
