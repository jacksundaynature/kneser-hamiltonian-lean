import N8Good2

/-! N8 step, toward S2b/c: all gliders of speed `≥ a` force all runs of length `≥ a`. -/

namespace MMN.N8Step

open KneserW MMN.Glider

theorem good_flatten {a : ℕ} : ∀ Ls : List (List Bool), (∀ L ∈ Ls, Good a L) → Good a Ls.flatten
  | [], _ => good_nil a
  | L :: Ls, h => by
    rw [List.flatten_cons]
    exact (h L (by simp)).append (good_flatten Ls (fun M hM => h M (by simp [hM])))

theorem good_or_nil {a : ℕ} {L : List Bool} (h : L = [] ∨ Good a L) : Good a L := by
  rcases h with rfl | h
  · exact good_nil a
  · exact h

theorem upWord_child {h U : List Bool} (hH : 0 < maxH h) (hU : U ∈ upWords h) (hne : U ≠ []) :
    ∃ oE ∈ children h, oE.2 = U := by
  rw [upWords_eq h hH] at hU
  rcases List.mem_append.mp hU with hU | hU
  · obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hU
    exact ⟨(ab.1+1, seg h (ab.1+1) ab.2), by
      simp only [children, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨ab, hab, rfl⟩), rfl⟩
  · simp at hU; exact absurd hU hne

theorem downWord_child {h V : List Bool} (hH : 0 < maxH h) (hV : V ∈ downWords h) :
    ∃ oE ∈ children h, oE.2 = V := by
  rw [downWords_eq h hH] at hV
  rcases List.mem_cons.mp hV with rfl | hV
  · refine ⟨(peak h, (seg h (peak h) ((dns h).headD 0)).map not), ?_, rfl⟩
    simp only [children, List.mem_append, List.mem_singleton]
    exact Or.inr trivial
  · obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hV
    exact ⟨(ab.1+1, (seg h (ab.1+1) ab.2).map not), by
      simp only [children, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨ab, hab, rfl⟩), rfl⟩

/-- All gliders of speed at least `a > 0` force all maximal runs to have length at least `a`. -/
theorem good_of_speed (a : ℕ) (ha : 0 < a) : ∀ N (W : List Bool), W.length ≤ N → IsDyck W →
    SpeedGe a W → Good a W := by
  intro N
  induction N with
  | zero =>
    intro W hl _ _
    have : W = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact good_nil a
  | succ N ih =>
    intro W hl hW hs
    rw [← hills_flatten W hW]
    apply good_flatten
    intro L hL
    obtain ⟨⟨o,h⟩, ho, rfl⟩ := List.mem_map.mp hL
    dsimp only
    have hh := hills_spec hW ho
    have hpr := hills_primitive hW ho
    have hlen := hills_length_le ho
    have hH : a ≤ maxH h := hs.hill_maxH ho
    -- the children are good
    have hchild : ∀ oE ∈ children h, oE.2 ≠ [] →
        Good a oE.2 ∧ oE.2.getD 0 false = true ∧ a ≤ maxH oE.2 := by
      intro oE hE hne
      have hsE := hs.child hW ho hE
      have hD := children_dyck h hh.1 hh.2 oE hE
      have hsh := children_short h hh.1 hh.2 oE hE
      exact ⟨ih _ (by omega) hD hsE, dyck_head hD hne, hsE.maxH_ge hD hne⟩
    have hU : ∀ U ∈ upWords h, U ≠ [] → Good a U ∧ U.getD 0 false = true ∧ a ≤ maxH U := by
      intro U hUm hne
      obtain ⟨oE, hE, rfl⟩ := upWord_child (by omega) hUm hne
      exact hchild oE hE hne
    have hV : ∀ V ∈ downWords h, V ≠ [] → Good a V ∧ V.getD 0 false = true ∧ a ≤ maxH V := by
      intro V hVm hne
      obtain ⟨oE, hE, rfl⟩ := downWord_child (by omega) hVm
      exact hchild oE hE hne
    obtain ⟨L1, r, hr, hc1⟩ := rise_split a (upWords h) (fun U hU' hne => ⟨(hU U hU' hne).1,
      (hU U hU' hne).2.1⟩)
    obtain ⟨L2, t, ht, hc2⟩ := fall_split a (downWords h) (fun V hV' hne => ⟨(hV V hV' hne).1,
      (hV V hV' hne).2.1⟩)
    have hra : a ≤ r := by
      rcases hc1 with ⟨-, rfl⟩ | ⟨-, -, -, i, hi, hne, rfl⟩
      · rw [upWords_length]; exact hH
      · have h1 := (hU _ (List.getElem_mem hi) hne).2.2
        have h2 := upWords_slope h i hi
        omega
    have hta : a ≤ t := by
      rcases hc2 with ⟨-, rfl⟩ | ⟨-, -, -, i, hi, hne, rfl⟩
      · rw [downWords_length]; exact hH
      · have h1 := (hV _ (List.getElem_mem hi) hne).2.2
        have h2 := downWords_slope h hh.1 hh.2 hpr i hi
        omega
    have hg1 : Good a L1 := good_or_nil (hc1.imp (fun h => h.1) (fun h => h.2.1))
    have hg2 : Good a L2 := good_or_nil (hc2.imp (fun h => h.1) (fun h => h.2.1))
    rw [← gapWords_reassemble h hh.1 hh.2 hpr, hr, ht]
    exact (hg1.append (good_replicate hra true)).append (hg2.append (good_replicate hta false))

end MMN.N8Step
