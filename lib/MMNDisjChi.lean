import MMNDisjOddFour

/-! Turning the set-theoretic chi pattern into a symbol mountain. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem mountain_wsum (x : Finset (Fin n)) (st : Fin n) (a : ℕ)
    (ho : ∀ j < a, st + (j : Fin n) ∈ x)
    (hz : ∀ j < a, st + ((a+j : ℕ) : Fin n) ∉ x) :
    ∀ d ≤ 2*a, wsum x st d = if d ≤ a then (d : ℤ) else 2*a-d := by
  intro d hd
  induction d with
  | zero => simp [wsum_zero]
  | succ d ih =>
    rw [wsum_succ, ih (by omega)]
    by_cases h : d < a
    · have hs : sgn x (st + (d : Fin n)) = 1 := by simp [sgn,ho d h]
      rw [hs]
      split_ifs <;> push_cast <;> omega
    · have hs : sgn x (st + (d : Fin n)) = -1 := by
        have hh := hz (d-a) (by omega)
        rw [show a+(d-a)=d by omega] at hh
        simp [sgn,hh]
      rw [hs]
      split_ifs <;> push_cast <;> omega

theorem mountain_last_matched (x : Finset (Fin n)) (st : Fin n) (a : ℕ) (ha : 1 ≤ a)
    (ho : ∀ j < a, st + (j : Fin n) ∈ x)
    (hz : ∀ j < a, st + ((a+j : ℕ) : Fin n) ∉ x) :
    st + ((2*a-1 : ℕ) : Fin n) ∈ fac x := by
  have hw := mountain_wsum x st a ho hz
  have hr : ret x st = 2*a := by
    apply ret_eq_of x st (2*a) (by omega)
    · rw [hw _ (by omega)]; split_ifs <;> push_cast <;> omega
    · intro d hd hd'
      rw [hw _ (by omega)]; split_ifs <;> push_cast <;> omega
  have hs : st ∈ x := by simpa using ho 0 (by omega)
  apply Finset.mem_image.mpr
  refine ⟨st,hs,?_⟩
  simp only [mate,hr]

theorem mountain_zeros_matched (x : Finset (Fin n)) (st : Fin n) (a : ℕ)
    (ho : ∀ j < a, st + (j : Fin n) ∈ x)
    (hz : ∀ j < a, st + ((a+j : ℕ) : Fin n) ∉ x) :
    ∀ j < a, st + ((a+j : ℕ) : Fin n) ∈ fac x := by
  intro j hj
  have hh := mountain_last_matched x (st + ((a-1-j : ℕ) : Fin n)) (j+1) (by omega)
    (fun k hk => by
      have ho' := ho (a-1-j+k) (by omega)
      simpa only [Nat.cast_add,add_assoc] using ho')
    (fun k hk => by
      have hz' := hz k (by omega)
      have he : (st + ((a-1-j : ℕ) : Fin n)) + ((j+1+k : ℕ) : Fin n) =
          st + ((a+k : ℕ) : Fin n) := by
        rw [add_assoc,← Nat.cast_add]
        congr 2
        omega
      rwa [he])
  convert hh using 1
  rw [add_assoc,← Nat.cast_add]
  congr 2
  omega

theorem mountain_size_bound (x : Finset (Fin n)) (st : Fin n) (a : ℕ)
    (ho : ∀ j < a, st + (j : Fin n) ∈ x)
    (hf : st + ((2*a : ℕ) : Fin n) ∉ x) : a ≤ x.card := by
  have ha : a < n := by
    by_contra hh
    have hj : 2*a % n < a := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_neZero n)) (by omega)
    have hm := ho (2*a % n) hj
    rw [fin_cast_mod] at hm
    exact hf hm
  let A := (Finset.range a).image (fun j : ℕ => st + (j : Fin n))
  have hA : A ⊆ x := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    exact ho j (Finset.mem_range.mp hj)
  have hcard : A.card = a := by
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj he
    have hfin := add_left_cancel he
    have hv := congrArg Fin.val hfin
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : i<n),
      Nat.mod_eq_of_lt (by omega : j<n)] using hv
  rw [← hcard]
  exact Finset.card_le_card hA

theorem mountain_symbol_prefix (x : Finset (Fin n)) (st : Fin n) (a : ℕ)
    (hn : 2*x.card+3 ≤ n)
    (ho : ∀ j < a, st + (j : Fin n) ∈ x)
    (hz : ∀ j < a, st + ((a+j : ℕ) : Fin n) ∉ x)
    (hf : st + ((2*a : ℕ) : Fin n) ∉ x)
    (hff : st + ((2*a : ℕ) : Fin n) ∉ fac x) :
    ∃ T, (sym x).rotate st.val = dk (bb a) ++ .free :: T ∧ Good T := by
  have ha := mountain_size_bound x st a ho hf
  have hlen : 2*a+1 ≤ n := by omega
  have hzero := mountain_zeros_matched x st a ho hz
  let S := (sym x).rotate st.val
  have hSl : S.length = n := by simp [S]
  have htake : S.take (2*a+1) = dk (bb a) ++ [.free] := by
    apply List.ext_getElem
    · simp [hSl,dk,bb]; omega
    · intro j hj hj'
      have hjn : j < n := by simp only [List.length_take,hSl] at hj; omega
      have hj2 : j < 2*a+1 := by simp only [List.length_take,hSl] at hj; omega
      rw [List.getElem_take]
      have hh := symbol_get x st.val S rfl j (by omega)
      have hcast : ((st.val+j : ℕ) : Fin n) = st + (j : Fin n) := by simp only [Nat.cast_add,Fin.cast_val_eq_self]
      rw [hcast] at hh
      rw [← hh]
      simp only [dk_bb] at hj' ⊢
      by_cases hja : j < a
      · rw [(symAt_one x _).mpr (ho j hja)]
        simp [O,Z,List.getElem_append_left,hja]
      · by_cases hjb : j < 2*a
        · have hj' : j-a < a := by omega
          have he : a+(j-a)=j := by omega
          have hsym := (symAt_zero x _).mpr ⟨hz (j-a) hj',hzero (j-a) hj'⟩
          rw [he] at hsym
          rw [hsym]
          rw [List.getElem_append_left (by simp [O,Z]; omega),
            List.getElem_append_right (by simp [O]; omega)]
          simp [Z]
        · have he : j = 2*a := by omega
          subst j
          rw [(symAt_free x _).mpr ⟨hf,hff⟩]
          rw [List.getElem_append_right (by simp [O,Z]; omega)]
          simp [O,Z,two_mul]
  have hs : (sym x).rotate st.val = dk (bb a) ++ .free :: S.drop (2*a+1) := by
    have hh := List.take_append_drop (2*a+1) S
    rw [htake] at hh
    simpa using hh.symm
  exact ⟨_,hs,good_tail x (by omega) st.val (dk (bb a)) _ (good_dk _ (dyck_bb a)) hs⟩

end MMN.Disj
