import MMNCut2

/-!
# Connectors (node N5) and the soliton content along a connector (node N6, block part)

Reference: T. Merino, T. Mütze, Namrata, "Kneser graphs are Hamiltonian", arXiv:2212.03918,
Sec. 5.1 (Lemma "connector", eq. (Vxy)).

* `unmatched_of_cut`: if the word of `y` read from `c` is `0 D₁ 0 D₂ ⋯` with Dyck words `D_m`,
  then `c` is an unmatched zero of `y` (`c ∉ y`, `c ∉ f y`).
* `connector`: two vertices that agree off `{a, b}`, where `b` is the start of a cut form of `x`
  and `a` the start of a cut form of `y`, satisfy `x ⊥ f y` and `y ⊥ f x`; this is exactly the
  hypothesis `hU` of `kneser_ham_of_connectors`.
* `bq_append`, `bq_hill`: the per-block soliton count `bq s D = #1s of r10^[s] D` is additive on
  Dyck words and a hill `1 u 0` adds one unit at every level `s ≤ depth u`. Together with
  `Q_xU` this gives the change of `Q` (hence of `W`) along a connector.
-/

namespace MMN

open Finset KneserFactor KneserW Fin.CommRing

variable {n : ℕ} [NeZero n]

/-! ## Heights in a cut form -/

theorem xU_cons (D : List Bool) (Ds : List (List Bool)) : xU (D :: Ds) = false :: (D ++ xU Ds) := by
  simp [xU]

theorem ht_xU : ∀ Ds : List (List Bool), (∀ D ∈ Ds, IsDyck D) → ht (xU Ds) = -(Ds.length : ℤ)
  | [], _ => by simp [xU]
  | D :: Ds, h => by
    rw [xU_cons, ht_cons, ht_append, (h D (by simp)).1,
      ht_xU Ds (fun E hE => h E (by simp [hE]))]
    simp

theorem ht_take_xU : ∀ Ds : List (List Bool), (∀ D ∈ Ds, IsDyck D) → ∀ o,
    ht (xU Ds) ≤ ht ((xU Ds).take o)
  | [], _, o => by simp [xU]
  | D :: Ds, h, o => by
    have hD := h D (by simp)
    have hDs : ∀ E ∈ Ds, IsDyck E := fun E hE => h E (by simp [hE])
    have h0 := ht_xU Ds hDs
    rw [xU_cons]
    rcases o with _ | o
    · simp only [ht_cons, ht_append, hD.1, h0, List.take_zero, ht_nil]; simp
    · rw [List.take_succ_cons, ht_cons, ht_cons, ht_append, hD.1, List.take_append, ht_append]
      have h1 := hD.2 o
      have h2 := ht_take_xU Ds hDs (o - D.length)
      simp only [Bool.false_eq_true, if_false]
      linarith

theorem ht_drop_xU (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (o : ℕ) :
    ht ((xU Ds).drop o) ≤ 0 := by
  have h := ht_append ((xU Ds).take o) ((xU Ds).drop o)
  rw [List.take_append_drop] at h
  have := ht_take_xU Ds hD o
  linarith

/-! ## Window sums as heights of the rotated word -/

theorem wsum_eq_ht (y : Finset (Fin n)) (c : Fin n) (o : ℕ) : ∀ d, o + d ≤ n →
    wsum y (c + (o : Fin n)) d = ht ((((word y).rotate c.val).drop o).take d)
  | 0, _ => by simp [wsum_zero]
  | d + 1, h => by
    rw [wsum_succ, wsum_eq_ht y c o d (by omega), List.take_succ, ht_append, List.getElem?_drop,
      word_rotate, List.getElem?_ofFn]
    have hlt : o + d < n := by omega
    simp only [hlt, dite_true, Option.toList_some, ht_cons, ht_nil, add_zero, sgn]
    congr 1
    have : c + (o : Fin n) + (d : Fin n) = c + (((o + d : ℕ) : Fin n)) := by push_cast; ring
    rw [this]
    by_cases hm : c + (((o + d : ℕ) : Fin n)) ∈ y <;> simp [hm]

/-- **A cut start is an unmatched zero.** -/
theorem unmatched_of_cut (y : Finset (Fin n)) (hy : 2 * y.card < n) (c : Fin n)
    (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D)
    (hcut : (word y).rotate c.val = xU Ds) : c ∉ y ∧ c ∉ fac y := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hcy : c ∉ y := by
    have h := congrArg (fun l => l[0]?) hcut
    obtain ⟨D, Ds', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [word_rotate, List.getElem?_ofFn, xU_cons] at h
    simpa [hn0] using h
  refine ⟨hcy, fun hcf => ?_⟩
  obtain ⟨i, hi, hmi⟩ : ∃ i ∈ y, mate y i = c := by simpa [fac] using hcf
  obtain ⟨h2, hlt, h0, -⟩ := ret_spec y hy i hi
  have hs := wsum_succ y i (ret y i - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ ret y i), h0] at hs
  have hsg : sgn y (i + ((ret y i - 1 : ℕ) : Fin n)) = -1 := by
    have : i + ((ret y i - 1 : ℕ) : Fin n) = c := hmi
    simp only [sgn, this, hcy, if_false]
  have hic : i = c + ((n - (ret y i - 1) : ℕ) : Fin n) := by
    have : c = i + ((ret y i - 1 : ℕ) : Fin n) := hmi.symm
    rw [this, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega), Fin.natCast_self, add_zero]
  have hw := wsum_eq_ht y c (n - (ret y i - 1)) (ret y i - 1) (by omega)
  rw [← hic] at hw
  have hlen : (((word y).rotate c.val).drop (n - (ret y i - 1))).length ≤ ret y i - 1 := by
    simp [word]; omega
  rw [List.take_of_length_le hlen, hcut] at hw
  have := ht_drop_xU Ds hD (n - (ret y i - 1))
  linarith

/-- **Lemma connector** (in the form used by `kneser_ham_of_connectors`). If `x` and `y` agree off
`{a, b}`, `x` read from `b` and `y` read from `a` are cut forms, then `x ⊥ f y` and `y ⊥ f x`. -/
theorem connector (x y : Finset (Fin n)) (hx : 2 * x.card < n) (hy : 2 * y.card < n) (a b : Fin n)
    (Dx Dy : List (List Bool)) (hnx : Dx ≠ []) (hny : Dy ≠ [])
    (hDx : ∀ D ∈ Dx, IsDyck D) (hDy : ∀ D ∈ Dy, IsDyck D)
    (hcx : (word x).rotate b.val = xU Dx) (hcy : (word y).rotate a.val = xU Dy)
    (hxy : ∀ j, j ≠ a → j ≠ b → (j ∈ x ↔ j ∈ y)) :
    Disjoint x (fac y) ∧ Disjoint y (fac x) := by
  have ha := unmatched_of_cut y hy a Dy hny hDy hcy
  have hb := unmatched_of_cut x hx b Dx hnx hDx hcx
  constructor
  · rw [Finset.disjoint_left]
    intro j hj hjf
    by_cases hja : j = a
    · exact ha.2 (hja ▸ hjf)
    by_cases hjb : j = b
    · exact hb.1 (hjb ▸ hj)
    exact Finset.disjoint_left.mp (disjoint_fac y hy) ((hxy j hja hjb).1 hj) hjf
  · rw [Finset.disjoint_left]
    intro j hj hjf
    by_cases hjb : j = b
    · exact hb.2 (hjb ▸ hjf)
    by_cases hja : j = a
    · exact ha.1 (hja ▸ hj)
    exact Finset.disjoint_left.mp (disjoint_fac x hx) ((hxy j hja hjb).2 hj) hjf

/-! ## Soliton content of blocks (node N6) -/

/-- Number of solitons of height `> s` in a Dyck block. -/
def bq (s : ℕ) (D : List Bool) : ℕ := (r10^[s] D).count true

theorem r10_nil : r10 [] = [] := by simp [r10]

theorem iterate_r10_nil : ∀ s, r10^[s] [] = []
  | 0 => rfl
  | s + 1 => by rw [Function.iterate_succ_apply', iterate_r10_nil s, r10_nil]

theorem dyck_sep {D : List Bool} (hD : IsDyck D) (E : List Bool) : Sep D E := by
  left
  rcases eq_or_ne D [] with rfl | hne
  · simp
  · obtain ⟨m, rfl⟩ := hD.shape hne
    rw [← List.cons_append, List.getLast?_append]; simp

theorem dyck_append {D E : List Bool} (hD : IsDyck D) (hE : IsDyck E) : IsDyck (D ++ E) := by
  refine ⟨by rw [ht_append, hD.1, hE.1]; simp, fun i => ?_⟩
  rw [List.take_append, ht_append]
  have := hD.2 i
  by_cases hi : i ≤ D.length
  · have : D.take i ++ E.take (i - D.length) = D.take i := by
      rw [show i - D.length = 0 by omega]; simp
    have h2 := hE.2 (i - D.length)
    linarith
  · rw [List.take_of_length_le (by omega), hD.1]
    simpa using hE.2 (i - D.length)

theorem iterate_r10_append {D E : List Bool} (hD : IsDyck D) (hE : IsDyck E) :
    ∀ s, r10^[s] (D ++ E) = r10^[s] D ++ r10^[s] E
  | 0 => rfl
  | s + 1 => by
    rw [Function.iterate_succ_apply', iterate_r10_append hD hE s,
      r10_append _ _ (dyck_sep (hD.iterate_r10 s) _), Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem bq_append {D E : List Bool} (hD : IsDyck D) (hE : IsDyck E) (s : ℕ) :
    bq s (D ++ E) = bq s D + bq s E := by
  simp [bq, iterate_r10_append hD hE s, List.count_append]

theorem r10_hill {u : List Bool} (hu : IsDyck u) (hne : u ≠ []) :
    r10 (true :: (u ++ [false])) = true :: (r10 u ++ [false]) := by
  obtain ⟨m, hm⟩ := hu.shape hne
  have h1 : true :: (u ++ [false]) = true :: true :: ((m ++ [false]) ++ [false]) := by
    rw [hm]; simp
  rw [h1, r10_tt, show true :: ((m ++ [false]) ++ [false]) = u ++ [false] by rw [hm]; simp,
    r10_append u [false] (dyck_sep hu _)]
  simp

/-- `hillOn u s`: the hill `1 u 0` still contains a soliton after `s` rounds. -/
def hillOn (u : List Bool) (s : ℕ) : Prop := s = 0 ∨ r10^[s - 1] u ≠ []

instance (u : List Bool) (s : ℕ) : Decidable (hillOn u s) := by unfold hillOn; infer_instance

theorem hillOn_of_ne {u : List Bool} {s : ℕ} (h : r10^[s] u ≠ []) : hillOn u s := by
  rcases s with _ | s
  · left; rfl
  · right
    intro h0
    apply h
    simp only [Nat.add_sub_cancel] at h0
    rw [Function.iterate_succ_apply', h0, r10_nil]

theorem iterate_hill {u : List Bool} (hu : IsDyck u) : ∀ s, hillOn u s →
    r10^[s] (true :: (u ++ [false])) = true :: (r10^[s] u ++ [false])
  | 0, _ => rfl
  | s + 1, h => by
    have h' : r10^[s] u ≠ [] := by
      rcases h with h | h
      · omega
      · simpa using h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_hill hu s (hillOn_of_ne h'), r10_hill (hu.iterate_r10 s) h']

theorem iterate_hill_off {u : List Bool} (hu : IsDyck u) :
    ∀ s, r10^[s] u = [] → r10^[s + 1] (true :: (u ++ [false])) = []
  | 0, h => by
    simp only [Function.iterate_zero, id] at h
    subst h
    simp [r10_nil]
  | s + 1, h => by
    by_cases h' : r10^[s] u = []
    · rw [Function.iterate_succ_apply', iterate_hill_off hu s h', r10_nil]
    · rw [Function.iterate_succ_apply', iterate_hill hu (s + 1) (Or.inr (by simpa using h')), h]
      simp [r10_nil]

/-- **A hill adds one soliton at every level it reaches.** -/
theorem bq_hill {u : List Bool} (hu : IsDyck u) (s : ℕ) :
    bq s (true :: (u ++ [false])) = bq s u + if hillOn u s then 1 else 0 := by
  by_cases hc : hillOn u s
  · rw [bq, iterate_hill hu s hc, if_pos hc, bq]
    simp [List.count_cons, List.count_append]
  · rw [if_neg hc]
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by unfold hillOn at hc; omega⟩
    have h0 : r10^[s'] u = [] := by unfold hillOn at hc; push_neg at hc; simpa using hc.2
    rw [bq, iterate_hill_off hu s' h0, bq, Function.iterate_succ_apply', h0, r10_nil]
    simp

end MMN
