import MMNRulesQ
import MMNRulesCard

/-! Generic partition consequences and block-count tools for the connector rules. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem psi_perm {a b : List ℕ} (h : a.Perm b) : psi a = psi b := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
    (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _)
  exact (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)

theorem asc_eq_reverse {V : List ℕ} (hV : V.Pairwise (· ≥ ·)) : asc V = V.reverse := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_mergeSort' _ _)
  · simpa only [List.pairwise_reverse] using hV
  · exact (List.mergeSort_perm _ _).trans (List.reverse_perm V).symm

@[simp] theorem Vl_length (a : List Bool) : (Vl a).length = gap a 0 := by simp [Vl]

theorem asc_vv (x : Finset (Fin n)) (hx : 2 * x.card < n) (j : ℕ)
    (hj : j < nuV x) : (asc (Vl (MMN.word x))).getD j 0 = vv x (j + 1) := by
  obtain ⟨he, hv⟩ := isPart_psiX x hx
  rw [he] at hv
  rw [asc_eq_reverse hv.1, List.getD_reverse j (by simpa [nuV] using hj)]
  simp only [Vl_length, vv, nuV, Nat.sub_sub]
  congr 1 <;> omega

theorem Vl_positive (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ∀ a ∈ Vl (MMN.word x), 0 < a := by
  obtain ⟨he, hv⟩ := isPart_psiX x hx
  rw [he] at hv
  exact hv.2.1

theorem Vl_sum (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    (Vl (MMN.word x)).sum = x.card := by
  obtain ⟨he, hv⟩ := isPart_psiX x hx
  rw [he] at hv
  exact hv.2.2

/-- If all later counts vanish, no speed exceeds the vanishing level. -/
theorem Vl_le_of_Q_zero (a : List Bool) (b : ℕ) (hb : ∀ s, b ≤ s → Q s a = 0) :
    ∀ v ∈ Vl a, v ≤ b := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  let L := (List.range a.length).filter fun s => decide (i < gap a s)
  have hsub : L ⊆ List.range b := by
    intro s hs
    have hs' := List.mem_filter.mp hs
    have hsi : i < gap a s := of_decide_eq_true hs'.2
    have hsb : s < b := by
      by_contra h
      have hq := hb s (by omega)
      simp [gap, hq] at hsi
    simpa using hsb
  simpa using (List.subperm_of_subset ((List.nodup_range (n := a.length)).filter _) hsub).length_le

/-- A positive receiver and an upper speed bound turn a height move from speed 1 into part1. -/
theorem part_from_one (x y : Finset (Fin n)) (hx : 2 * x.card < n) (hy : 2 * y.card < n)
    (hc : y.card = x.card) (b : ℕ) (hb : 0 < b)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ 0 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ b then 1 else 0))
    (hbound : ∀ a ∈ Vl (MMN.word x), a ≤ b) :
    PLT (psiX x) (psiX y) ∧ (V23 x → Gap2 x.card (psiX x) (psiX y)) := by
  obtain ⟨ha, hb', hp⟩ := Vl_move (MMN.word x) (MMN.word y) 0 b (by omega)
    (by simp [MMN.word]) (gap_antitone x hx) (gap_antitone y hy) hQ
  have hrec : b ∈ (Vl (MMN.word x)).erase 1 := by rcases hb' with h | h; omega; exact h
  have hpsi : psiX y = psi (mv (Vl (MMN.word x)) 0 b) := psi_perm hp
  rw [hpsi]
  refine ⟨part_i _ (Vl_positive x hx) 0 b ha hrec (by omega), ?_⟩
  intro hv
  have hlen : 3 ≤ (Vl (MMN.word x)).length := by simpa [nuV] using hv.1
  have hmem (j : ℕ) (hj : j < (Vl (MMN.word x)).length) :
      (asc (Vl (MMN.word x))).getD j 0 ∈ Vl (MMN.word x) := by
    have hh : j < (asc (Vl (MMN.word x))).length := by simpa [asc] using hj
    have hm := List.getElem_mem (l := asc (Vl (MMN.word x))) (n := j) hh
    rw [List.getD_eq_getElem _ _ hh]
    simpa only [asc, List.mem_mergeSort] using hm
  have h2 : 0 < (asc (Vl (MMN.word x))).getD 1 0 := Vl_positive x hx _ (hmem 1 (by omega))
  have h3 := hbound _ (hmem 2 (by omega))
  have h23 : (asc (Vl (MMN.word x))).getD 1 0 < (asc (Vl (MMN.word x))).getD 2 0 := by
    rw [asc_vv x hx 1 (by have := hv.1; omega), asc_vv x hx 2 (by have := hv.1; omega)]
    exact hv.2
  have ht := part_ii _ (Vl_positive x hx) 0 b ha hrec hlen h23 (by omega) h3
  simpa only [Vl_sum x hx, psiX] using ht

/-- A count move that splits a unit from the smallest speed gives the predecessor. -/
theorem predecessor_of_counts (x y : Finset (Fin n))
    (hx : 2 * x.card < n) (hy : 2 * y.card < n) (hnu : 1 ≤ nuV x)
    (a : ℕ) (ha : a = vv x 1) (ha2 : 2 ≤ a)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ a - 1 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ 0 then 1 else 0)) :
    Succ x.card (psiX y) (psiX x) := by
  have hmin : (asc (Vl (MMN.word x))).getD 0 0 = a := by
    rw [asc_vv x hx 0 (by omega)]
    exact ha.symm
  obtain ⟨_, _, hp⟩ := Vl_move (MMN.word x) (MMN.word y) (a - 1) 0 (by omega)
    (by simp [MMN.word]) (gap_antitone x hx) (gap_antitone y hy) hQ
  have hpsi : psiX y = psi (mv (Vl (MMN.word x)) (a - 1) 0) := psi_perm hp
  have ht := part_iii _ (Vl_positive x hx) (by rw [hmin]; exact ha2)
  rw [hpsi]
  simpa only [Vl_sum x hx, hmin, psiX] using ht

/-- Equal donor and receiver heights cancel the count change. -/
theorem unchanged_of_counts (x y : Finset (Fin n)) (a : ℕ)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ a then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ a then 1 else 0)) : psiX y = psiX x := by
  apply psi_eq_of_Q_eq _ _ (by simp [MMN.word])
  intro s
  exact Nat.add_right_cancel (hQ s)

/-- Moving a unit upwards gives a strict increase, assuming the geometric height bound. -/
theorem increase_of_counts (x y : Finset (Fin n))
    (hx : 2 * x.card < n) (hy : 2 * y.card < n) (a b : ℕ) (hab : a + 1 ≤ b)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ a then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ b then 1 else 0)) : PLT (psiX x) (psiX y) := by
  obtain ⟨ha, hb, hp⟩ := Vl_move (MMN.word x) (MMN.word y) a b (by omega)
    (by simp [MMN.word]) (gap_antitone x hx) (gap_antitone y hy) hQ
  have hrec : b ∈ (Vl (MMN.word x)).erase (a + 1) := by rcases hb with h | h; omega; exact h
  have hpsi : psiX y = psi (mv (Vl (MMN.word x)) a b) := psi_perm hp
  rw [hpsi]
  exact part_i _ (Vl_positive x hx) a b ha hrec hab

/-- A donor at or below v2 and a receiver at or above v3 skip a partition. -/
theorem gap_of_counts (x y : Finset (Fin n))
    (hx : 2 * x.card < n) (hy : 2 * y.card < n) (hv : V23 x)
    (a b : ℕ) (ha : a + 1 ≤ vv x 2) (hb : vv x 3 ≤ b)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ a then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ b then 1 else 0)) : Gap2 x.card (psiX x) (psiX y) := by
  have h23 := hv.2
  have hn := hv.1
  have hab : a + 1 < b := by omega
  obtain ⟨ha', hb', hp⟩ := Vl_move (MMN.word x) (MMN.word y) a b (by omega)
    (by simp [MMN.word]) (gap_antitone x hx) (gap_antitone y hy) hQ
  have hrec : b ∈ (Vl (MMN.word x)).erase (a + 1) := by rcases hb' with h | h; omega; exact h
  have hpsi : psiX y = psi (mv (Vl (MMN.word x)) a b) := psi_perm hp
  rw [hpsi]
  have hvv1 := asc_vv x hx 1 (by omega)
  have hvv2 := asc_vv x hx 2 (by omega)
  have ht := part_ii _ (Vl_positive x hx) a b ha' hrec
    (by simpa only [Vl_length, nuV] using hn)
    (by simpa only [hvv1, hvv2] using h23)
    (by simpa only [hvv1] using ha) (by simpa only [hvv2] using hb)
  simpa only [Vl_sum x hx, psiX] using ht

end MMN.Rules
