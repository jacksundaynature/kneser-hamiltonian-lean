import MMNDisjCoverOdd

/-! Constructive coverage by the nine fixed connector domains. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- The original set-theoretic chi pattern. -/
def chiPat (p : Fin n) (a : ℕ) (z : Finset (Fin n)) : Prop :=
  ∃ st : Fin n, (∀ j < a, st + (j : Fin n) ∈ z) ∧ (∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ z) ∧
    st + ((2 * a : ℕ) : Fin n) ∉ z ∧ st + ((2 * a : ℕ) : Fin n) ∉ fac z ∧
    ∃ j < a, p = st + (((if a % 2 = 0 then a else 0) + j : ℕ) : Fin n)

theorem coverage_proved (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3  ≤  n)
    (hnu : 2  ≤  nuV x) (hchi : chiPat p (vv x 1) x) :
    ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i p x := by
  obtain ⟨st,ho,hz,hf,hff,j,hj,hp⟩ := hchi
  let a := vv x 1
  have ha : 1 ≤ a := by dsimp [a]; omega
  obtain ⟨T,hs,hT⟩ := mountain_symbol_prefix x st a hn ho hz hf hff
  have hp' : ((st.val+(if a%2=0 then a else 0)+j : ℕ) : Fin n) = p := by
    simpa only [Nat.cast_add,Fin.cast_val_eq_self,add_assoc] using hp.symm
  rcases good_leading T hT with ⟨c,u,hu,ht⟩ | ⟨c,w,R,hw,hR,ht⟩
  · have hc := mountain_free_count (by omega : 2*x.card<n) hs
    have hdu : (dk u).count .free = 0 := List.count_eq_zero.mpr (free_not_mem_dk u)
    rw [ht,List.count_append,hdu,Nat.add_zero] at hc
    simp only [F,List.count_replicate_self] at hc
    have hell : 3 ≤ ell x := by unfold ell; omega
    exact cover_long_free p x st.val a c j (dk u) st.isLt ha (by omega) hj
      (by simpa [ht] using hs) hp' hnu rfl (by intro _; right; omega)
  · by_cases hlong : 2 ≤ c ∧ (a%2=0 ∨ a≠1)
    · apply cover_long_free p x st.val a c j (dk w ++ .free :: R) st.isLt ha hlong.1 hj
        (by simpa [ht,Tail,List.append_assoc] using hs) hp' hnu rfl
      intro hodd
      left
      have := hlong.2
      omega
    · by_cases heven : a%2=0
      · have hc : c ≤ 1 := by omega
        refine ⟨3,by omega,by omega,st.val,a,c,w,R,st.isLt,ha,?_,?_,rfl,heven,hc,hw⟩
        · simpa [ht,Tail,dk_bb_pos a ha,List.append_assoc,F_cons_append] using hs
        · exact ⟨a+j,by omega,by omega,by simpa [heven,Nat.add_assoc] using hp'⟩
      · obtain ⟨t,u,htgood,htf,hu,hRu⟩ := good_trailing R hR
        have hs' : (sym x).rotate st.val = dk (bb a) ++ .free :: (Tail c w t ++ dk u) := by
          simpa [ht,hRu,tail_append,Tail,List.append_assoc] using hs
        have hp0 : ((st.val+j : ℕ) : Fin n) = p := by simpa [heven] using hp'
        obtain ⟨r,hr,hsr,hpr⟩ := present_suffix x p st.val a j u (Tail c w t) hj hs' hp0
        apply cover_five_shape p x r a c u w t hn hr hu ha hw htgood htf
          (by simpa [Tail,List.append_assoc,F_cons_append] using hsr) hpr rfl
          (by omega) (by omega)

end MMN.Disj
#print axioms MMN.Disj.coverage_proved
