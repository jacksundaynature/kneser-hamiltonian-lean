import MMNRulesInj56
import MMNRulesUnique67

/-! Reverse parsing of the wrapping edit in rule 8. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem EndsF_F (e : ℕ) : EndsF (F e) := by
  cases e with
  | zero => exact Or.inl rfl
  | succ e =>
    right
    simp [F, List.getLast?_replicate]

theorem eight_image_cut (y : Finset (Fin n)) (p : Fin n) (r : ℕ) (u : List Bool) (c b e : ℕ)
    (hy : (sym y).rotate r = img8 u c b e) (hp : hits p r u.length (u.length+1)) :
    ∃ q, q < n ∧
      (sym y).rotate q = dk ((true :: (u ++ [true, false, false]))) ++ Sym.free :: (F c ++ dk (bb (b-1)) ++ Sym.free :: F e) ∧
      ((q + (u.length+1) : ℕ) : Fin n) = p := by
  let A := dk u ++ [Sym.one, Sym.zero, Sym.zero] ++ F c ++ [Sym.free] ++ O (b-1) ++ Z (b-1) ++ [Sym.free] ++ F e
  have hA : (sym y).rotate r = A ++ [Sym.one] := hy
  have hlen : A.length + 1 = n := by
    have hh := congrArg List.length hA
    simpa using hh.symm
  let q := (r + A.length) % n
  refine ⟨q, Nat.mod_lt _ (Nat.pos_of_neZero n), ?_, ?_⟩
  · have hh := rotate_after_prefix y r A [Sym.one] hA
    simpa only [q, A, dk_cons, dk_append, dk_nil, dk_bb, ite_true, Bool.false_eq_true, ite_false, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append, F_cons_append] using hh
  · obtain ⟨j, hj0, hj1, hj⟩ := hp
    have hju : j = u.length := by omega
    rw [← hj, hju]
    have hc : (q : Fin n) + (u.length + 1 : ℕ) = (r : Fin n) + (u.length : Fin n) := by
      have hz : ((A.length+1 : ℕ) : Fin n) = 0 := by rw [hlen]; simp
      simp only [Nat.cast_add, Nat.cast_one] at hz
      simp only [q, fin_cast_mod, Nat.cast_add, Nat.cast_one]
      calc
        (r : Fin n) + (A.length : Fin n) + ((u.length : Fin n) + 1) =
            (r : Fin n) + (u.length : Fin n) + ((A.length : Fin n) + 1) := by ring
        _ = _ := by rw [hz]; simp
    simpa only [Nat.cast_add] using hc

theorem rule_inj_eight (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 8 v p x y) (h' : Rel 8 v' p x' y) : x = x' := by
  obtain ⟨r, u, c, b, e, hx, hy⟩ := h
  obtain ⟨r', u', c', b', e', hx', hy'⟩ := h'
  obtain ⟨hr, hu, hb, hs, hp, hv, hbv, hbc⟩ := hx
  obtain ⟨hr', hu', hb', hs', hp', hv', hbv', hbc'⟩ := hx'
  obtain ⟨q, hq, hS, hpq⟩ := eight_image_cut y p r u c b e hy hp
  obtain ⟨q', hq', hS', hpq'⟩ := eight_image_cut y p r' u' c' b' e' hy' hp'
  let D := (true :: (u ++ [true, false, false]))
  let D' := (true :: (u' ++ [true, false, false]))
  let B := F c ++ dk (bb (b-1)) ++ Sym.free :: F e
  let B' := F c' ++ dk (bb (b'-1)) ++ Sym.free :: F e'
  have hlast : (dk D ++ Sym.free :: B).getLast? = some Sym.free := by
    simpa only [B, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      last_free_of_EndsF (dk D ++ [Sym.free] ++ F c ++ dk (bb (b-1))) (F e) (EndsF_F e)
  have hlast' : (dk D' ++ Sym.free :: B').getLast? = some Sym.free := by
    simpa only [B', List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      last_free_of_EndsF (dk D' ++ [Sym.free] ++ F c' ++ dk (bb (b'-1))) (F e') (EndsF_F e')
  have hqq := dk_anchor y p q q' D D' B B' hq hq' hS hS' hlast hlast'
    (u.length+1) (u'.length+1) (by simp [D]) (by simp [D']) hpq hpq'
  subst q'
  obtain ⟨hD, hB⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) (hS.symm.trans hS')
  have huu : u = u' := by
    have hh := dk_injective hD
    simpa using hh
  have hrr := rotation_of_single_hit p r r' u.length hr hr' hp (by simpa only [huu] using hp')
  have hbb : b = b' := by
    have hh := congrArg (List.count Sym.one) hB
    simp only [List.count_append, dk_bb, O, Z, F, List.count_cons, List.count_replicate] at hh
    simp at hh
    omega
  clear hbv'; subst b'; subst r'; subst u'
  have he : F c ++ (dk (bb (b-1)) ++ Sym.free :: F e) =
      F c' ++ (dk (bb (b-1)) ++ Sym.free :: F e') := by simpa only [List.append_assoc] using hB
  have hcc : c = c' := by
    by_cases hb2 : 2 ≤ b
    · have hdp : Dp (bb (b-1)) := ⟨dyck_bb _, by simp only [ne_eq, bb_eq_nil]; omega⟩
      have hh (t : List Sym) : (dk (bb (b-1)) ++ t).head? = some Sym.one := by
        rw [List.head?_append, dk_head_one _ hdp]; rfl
      exact (free_run_unique c c' _ _ (hh _) (hh _) he).1
    · rcases hbc with hb2' | hc
      · omega
      rcases hbc' with hb2' | hc'
      · omega
      omega
  have hee : e = e' := by
    have hh := congrArg List.length he
    simp only [List.length_append, List.length_cons, F, List.length_replicate] at hh
    omega
  subst c'; subst e'
  exact equal_images_of_rotation x x' r _ hs hs'

end MMN.Rules
