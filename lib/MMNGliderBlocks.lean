import MMNGliderPrimitive
import MMNGlider

namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing

theorem isSep_iff (L : List Bool) (t : ℕ) :
    isSep L t = true ↔ ∀ u, u ≤ t → hAt L (t+1) < hAt L u := by
  simp only [isSep, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor <;> intro h u hu <;> exact h u (by omega)

/-- In the absence of a new strict minimum, a previous minimum remains a lower bound. -/
theorem no_sep_floor (L : List Bool) (a b : ℕ) (ha : isSep L a = true)
    (hn : ∀ t, a < t → t < b → isSep L t ≠ true) :
    ∀ t, a+1 ≤ t → t ≤ b → hAt L (a+1) ≤ hAt L t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro hat htb
    by_cases he : t = a+1
    · rw [he]
    · have htn : isSep L (t-1) ≠ true := hn (t-1) (by omega) (by omega)
      have hnot : ¬ (∀ u, u ≤ t-1 → hAt L ((t-1)+1) < hAt L u) := by
        intro h
        exact htn ((isSep_iff L (t-1)).mpr h)
      push_neg at hnot
      obtain ⟨u,hu,hut⟩ := hnot
      have ht0 : t-1+1 = t := by omega
      rw [ht0] at hut
      by_cases hua : u ≤ a
      · have hh := (isSep_iff L a).mp ha u hua
        omega
      · have hh := ih u (by omega) (by omega) (by omega)
        omega

/-- If the total height is a global minimum, every block cut by new minima is Dyck. -/
theorem blocks_dyck (L : List Bool) (hmin : ∀ t, ht L ≤ hAt L t) :
    ∀ oD ∈ blocks L, IsDyck oD.2 := by
  intro oD hoD
  let ss := (List.range L.length).filter (isSep L) ++ [L.length]
  have hss : ss.Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_lt_range.filter _, by simp, ?_⟩
    intro a ha b hb
    have ha' := List.mem_range.mp (List.mem_filter.mp ha).1
    have he : b = L.length := by simpa using hb
    omega
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp hoD
  change (a,b) ∈ ss.zip ss.tail at hab
  have hab' := zip_tail_lt hss hab
  have hm := List.of_mem_zip hab
  have ha : a ∈ ss := hm.1
  have hb : b ∈ ss := List.mem_of_mem_tail hm.2
  have hbl : b ≤ L.length := by
    rcases List.mem_append.mp hb with h | h
    · have := List.mem_range.mp (List.mem_filter.mp h).1; omega
    · have he : b = L.length := by simpa using h
      omega
  have has : isSep L a = true := by
    rcases List.mem_append.mp ha with h | h
    · exact (List.mem_filter.mp h).2
    · have : a = L.length := by simpa using h
      omega
  have hnone : ∀ t, a < t → t < b → isSep L t ≠ true := by
    intro t hat htb hsep
    have ht : t ∈ ss := List.mem_append_left _
      (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hsep⟩)
    exact no_between_zip_tail hss hab ht ⟨hat,htb⟩
  have hfloor := no_sep_floor L a b has hnone
  have hend : hAt L b = hAt L (a+1) := by
    have hge := hfloor b (by omega) le_rfl
    rcases List.mem_append.mp hb with hb | hb
    · have hbs := (List.mem_filter.mp hb).2
      have hbl' := List.mem_range.mp (List.mem_filter.mp hb).1
      have hlt := (isSep_iff L b).mp hbs (a+1) (by omega)
      have hstep := hAt_step L b hbl' false
      split at hstep <;> omega
    · have he : b = L.length := by simpa using hb
      have hle := hmin (a+1)
      rw [he, hAt_length]
      rw [he, hAt_length] at hge
      omega
  rw [← he]
  exact dyck_seg L (by omega) hend hfloor

/-- The chosen unmatched cut has minimum height at its right endpoint. -/
theorem cut_word_min {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n) :
    ∀ t, ht ((word x).rotate (cut0 x).val) ≤ hAt ((word x).rotate (cut0 x).val) t := by
  have hc := cut0_spec x hx
  obtain ⟨Ds,hne,hD,hword,_⟩ := MMN.cut_exists x hx (cut0 x) hc.1 hc.2
  rw [hword]
  exact MMN.ht_take_xU Ds hD

theorem cut_blocks_dyck {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n) :
    ∀ oD ∈ blocks ((word x).rotate (cut0 x).val), IsDyck oD.2 :=
  blocks_dyck _ (cut_word_min x hx)

/-- Vertex gliders have equal, strictly positive side lengths. -/
theorem gliders_wf {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n) :
    ∀ g ∈ gliders x, g.A.length = g.B.length ∧ 1 ≤ g.A.length := by
  intro g hg
  simp only [gliders, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨oD,hoD,q,hq,rfl⟩ := hg
  simpa only [List.length_map] using gamma_wf oD.2 (cut_blocks_dyck x hx oD hoD) q hq

#print axioms cut_blocks_dyck
#print axioms gliders_wf

end MMN.Glider
