import N8Good

/-! N8 step, toward S2b/c: if all gliders of a Dyck word have speed at least `a`, then all of its
maximal runs have length at least `a`. Proof through the frame `rise U ++ fall V` of a hill. -/

namespace MMN.N8Step

open KneserW MMN.Glider

/-- Fuel independence of `gammaF` beyond the length. -/
theorem gammaF_fuel : ∀ (f f' : ℕ) (D : List Bool), IsDyck D → D.length < f → D.length < f' →
    gammaF f D = gammaF f' D
  | 0, _, _, _, h, _ => by omega
  | _, 0, _, _, _, h => by omega
  | f+1, f'+1, D, hD, h1, h2 => by
    rw [gammaF_succ, gammaF_succ]
    apply List.flatMap_congr
    intro oh ho
    have hh := hills_spec hD ho
    have hl := hills_length_le ho
    congr 2
    apply List.flatMap_congr
    intro oE hE
    have hs := children_short oh.2 hh.1 hh.2 oE hE
    rw [gammaF_fuel f f' oE.2 (children_dyck oh.2 hh.1 hh.2 oE hE) (by omega) (by omega)]

def SpeedGe (a : ℕ) (W : List Bool) : Prop := ∀ g ∈ gamma W, a ≤ g.speed

theorem SpeedGe.child {a : ℕ} {W : List Bool} (hW : IsDyck W) (hs : SpeedGe a W) {o : ℕ}
    {h : List Bool} (ho : (o,h) ∈ hills W) {oE : ℕ × List Bool} (hE : oE ∈ children h) :
    SpeedGe a oE.2 := by
  intro g hg
  have hh := hills_spec hW ho
  have hsh := children_short h hh.1 hh.2 oE hE
  have hl := hills_length_le ho
  unfold gamma at hg
  rw [gammaF_fuel _ W.length _ (children_dyck h hh.1 hh.2 oE hE) (by omega) (by omega)] at hg
  have := hs _ (mem_gammaF_child ho hE hg)
  simpa using this

theorem root_mem_gamma {W : List Bool} {o : ℕ} {h : List Bool} (ho : (o,h) ∈ hills W) :
    (Gl.mk (ups h) (dns h)).shift o ∈ gamma W := by
  unfold gamma
  rw [gammaF_succ]
  exact List.mem_flatMap.mpr ⟨(o,h),ho,List.mem_map.mpr
    ⟨⟨ups h,dns h⟩,List.mem_cons_self,rfl⟩⟩

theorem SpeedGe.hill_maxH {a : ℕ} {W : List Bool} (hs : SpeedGe a W) {o : ℕ}
    {h : List Bool} (ho : (o,h) ∈ hills W) : a ≤ maxH h := by
  have := hs _ (root_mem_gamma ho)
  simpa [Gl.speed, Gl.shift, ups] using this

theorem hills_ne_nil {E : List Bool} (hE : IsDyck E) (hne : E ≠ []) : ∃ o h, (o,h) ∈ hills E := by
  have hf := hills_flatten E hE
  rcases hh : hills E with _ | ⟨⟨o,h⟩, t⟩
  · rw [hh] at hf; simp at hf; exact absurd hf hne
  · exact ⟨o, h, by simp⟩

theorem SpeedGe.maxH_ge {a : ℕ} {E : List Bool} (hE : IsDyck E) (hne : E ≠ [])
    (hs : SpeedGe a E) : a ≤ maxH E := by
  obtain ⟨o, h, ho⟩ := hills_ne_nil hE hne
  exact (hs.hill_maxH ho).trans (hills_maxH_le E ho)

theorem dyck_head {E : List Bool} (hE : IsDyck E) (hne : E ≠ []) : E.getD 0 false = true := by
  rcases E with _ | ⟨b, E⟩
  · exact absurd rfl hne
  · have := hE.2 1
    cases b <;> simp_all

/-- The rise part: good up to a trailing run of ones. -/
theorem rise_split (a : ℕ) : ∀ Us : List (List Bool),
    (∀ U ∈ Us, U ≠ [] → Good a U ∧ U.getD 0 false = true) →
    ∃ L r, rise Us = L ++ List.replicate r true ∧
      ((L = [] ∧ r = Us.length) ∨
        (L ≠ [] ∧ Good a L ∧ L.getD 0 false = true ∧
          ∃ i, ∃ hi : i < Us.length, Us[i] ≠ [] ∧ r = Us.length - 1 - i))
  | [], _ => ⟨[], 0, by simp [rise], Or.inl ⟨rfl, rfl⟩⟩
  | U :: Us, hU => by
    obtain ⟨L, r, hr, hc⟩ := rise_split a Us (fun V hV => hU V (by simp [hV]))
    have hrise : rise (U :: Us) = true :: (U ++ rise Us) := by simp [rise]
    by_cases hUe : U = []
    · subst hUe
      rcases hc with ⟨rfl, hr0⟩ | ⟨hL, hg, h0, i, hi, hne, hri⟩
      · refine ⟨[], r+1, by rw [hrise, hr]; simp [List.replicate_succ], Or.inl ⟨rfl, by simp [hr0]⟩⟩
      · refine ⟨true :: L, r, by rw [hrise, hr]; simp, Or.inr ⟨by simp, hg.cons_same hL true h0,
          by simp, i+1, by simp; omega, by simpa using hne, by simp; omega⟩⟩
    · obtain ⟨hgU, hU0⟩ := hU U (by simp) hUe
      rcases hc with ⟨rfl, hr0⟩ | ⟨hL, hg, h0, i, hi, hne, hri⟩
      · refine ⟨true :: U, r, by rw [hrise, hr]; simp, Or.inr ⟨by simp,
          hgU.cons_same hUe true hU0, by simp, 0, by simp, by simpa using hUe, by simp [hr0]⟩⟩
      · have hUL : (U ++ L).getD 0 false = true := by
          rw [getD_app_lt _ _ (List.length_pos_iff.mpr hUe)]; exact hU0
        refine ⟨true :: (U ++ L), r, by rw [hrise, hr]; simp, Or.inr ⟨by simp,
          (hgU.append hg).cons_same (by simp [hUe]) true hUL, by simp, i+1, by simp; omega,
          by simpa using hne, by simp; omega⟩⟩

/-- The fall part: good up to a trailing run of zeros. -/
theorem fall_split (a : ℕ) : ∀ Vs : List (List Bool),
    (∀ V ∈ Vs, V ≠ [] → Good a V ∧ V.getD 0 false = true) →
    ∃ L t, fall Vs = L ++ List.replicate t false ∧
      ((L = [] ∧ t = Vs.length) ∨
        (L ≠ [] ∧ Good a L ∧ L.getD 0 false = false ∧
          ∃ i, ∃ hi : i < Vs.length, Vs[i] ≠ [] ∧ t = Vs.length - i))
  | [], _ => ⟨[], 0, by simp [fall], Or.inl ⟨rfl, rfl⟩⟩
  | V :: Vs, hV => by
    obtain ⟨L, t, ht, hc⟩ := fall_split a Vs (fun W hW => hV W (by simp [hW]))
    have hfall : fall (V :: Vs) = V.map not ++ (false :: fall Vs) := by simp [fall]
    by_cases hVe : V = []
    · subst hVe
      rcases hc with ⟨rfl, ht0⟩ | ⟨hL, hg, h0, i, hi, hne, hti⟩
      · refine ⟨[], t+1, by rw [hfall, ht]; simp [List.replicate_succ], Or.inl ⟨rfl, by simp [ht0]⟩⟩
      · refine ⟨false :: L, t, by rw [hfall, ht]; simp, Or.inr ⟨by simp, hg.cons_same hL false h0,
          by simp, i+1, by simp; omega, by simpa using hne, by simp; omega⟩⟩
    · obtain ⟨hgV, hV0⟩ := hV V (by simp) hVe
      have hVn : (V.map not).getD 0 false = false := by
        rw [getD_map_not _ (List.length_pos_iff.mpr hVe), hV0]; rfl
      have hVne : V.map not ≠ [] := by simpa using hVe
      rcases hc with ⟨rfl, ht0⟩ | ⟨hL, hg, h0, i, hi, hne, hti⟩
      · refine ⟨V.map not, t+1, by rw [hfall, ht]; simp [List.replicate_succ], Or.inr ⟨hVne,
          hgV.map_not, hVn, 0, by simp, by simpa using hVe, by simp [ht0]⟩⟩
      · refine ⟨V.map not ++ (false :: L), t, by rw [hfall, ht]; simp, Or.inr ⟨by simp,
          hgV.map_not.append (hg.cons_same hL false h0),
          by rw [getD_app_lt _ _ (List.length_pos_iff.mpr hVne)]; exact hVn,
          i+1, by simp; omega, by simpa using hne, by simp; omega⟩⟩

end MMN.N8Step
