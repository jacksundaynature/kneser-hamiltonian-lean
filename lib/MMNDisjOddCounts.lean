import MMNDisjShapes

/-! Counting invariants used in odd-domain separation. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem free_length_identity (L : List Sym) :
    (L.count .free : ℤ) + 2 * ones L = L.length + sh L := by
  induction L with
  | nil => simp
  | cons a L ih => cases a <;> simp [List.count_cons, sh_cons] <;> omega

theorem free_count_of_hill {x : Finset (Fin n)} {p : Fin n} {u : List Bool}
    {a : ℕ} {B : List Sym} (hn : 2*x.card < n) (hu : IsDyck u)
    (h : Hill x p u a B) : (sym x).count .free = ell x := by
  obtain ⟨r,j,hj,hs,hp⟩ := h
  have hP := good_append _ _ (good_dk u hu) (good_dk (bb a) (dyck_bb a))
  have hB := good_tail x hn r _ B hP hs
  have hg := good_append _ _ hP ((good_free_cons _).mpr hB)
  have hi := free_length_identity (dk u ++ dk (bb a) ++ .free :: B)
  rw [hg.tot, add_zero, ← hs] at hi
  have hc := (List.rotate_perm (sym x) r).count_eq Sym.free
  simp only [List.length_rotate, sym_length, ones_rotate, ones_sym, hc] at hi
  unfold ell
  omega

theorem vv2_eq_one_of_drop (x : Finset (Fin n)) (hn : 2*x.card < n)
    (h2 : 2 ≤ nuV x) (hdrop : gap (MMN.word x) 1 + 2 ≤ nuV x) : vv x 2 = 1 := by
  have hi : nuV x - 2 < gap (MMN.word x) 0 := by change nuV x - 2 < nuV x; omega
  have hf : ((List.range n).filter fun s => decide (nuV x - 2 < gap (MMN.word x) s)) = [0] := by
    have he : ((List.range n).filter fun s => decide (nuV x - 2 < gap (MMN.word x) s)) =
        ((List.range n).filter fun s => decide (s = 0)) := by
      apply List.filter_congr
      intro s hs
      apply decide_eq_decide.mpr
      by_cases h : s = 0
      · subst s; simp [hi]
      · have hm := (antitone_nat_of_succ_le (gap_antitone x hn)) (show 1 ≤ s by omega)
        have hh : ¬ nuV x - 2 < gap (MMN.word x) s := by omega
        simp [h,hh]
    rw [he]
    have hn0 := Nat.pos_of_neZero n
    rw [show n = 1 + (n-1) by omega, List.range_add]
    simp
  simp only [vv, Vl, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]
  simpa only [MMN.word, List.length_ofFn, List.length_cons, List.length_nil] using congrArg List.length hf

/-- Rule 9 displays two separate speed-one hills, so its second speed is one. -/
theorem pat9_vv2 {p : Fin n} {x : Finset (Fin n)} {r c e : ℕ} {u : List Bool}
    (hn : 2*x.card+3 ≤ n) (h : pat9 p x r u c e) : vv x 2 = 1 := by
  obtain ⟨hr,hu,hs,hp,hnu,hv3⟩ := h
  let A := dk u ++ dk (bb 1) ++ F c ++ F 3 ++ dk (bb 1) ++ F e ++ [.free]
  have hs' : (sym x).rotate r = A := by
    simpa [A,dk,bb,List.append_assoc] using hs
  have h1 := good_dk u hu.1
  have h2 := good_append _ _ h1 (good_dk (bb 1) (dyck_bb 1))
  have h3 := good_append _ _ h2 (good_F c)
  have h4 := good_append _ _ h3 (good_F 3)
  have h5 := good_append _ _ h4 (good_dk (bb 1) (dyck_bb 1))
  have h6 := good_append _ _ h5 (good_F e)
  have h7 := good_append _ _ h6 good_free
  have hQ (s : ℕ) : Q s (MMN.word x) = MMN.bq s u + 2 * (1-s) := by
    rw [Q_of_symbols x r A hs' h7 (by simp [A])]
    dsimp only [A]
    rw [SQ_append _ _ _ h6, SQ_append _ _ _ h5, SQ_append _ _ _ h4,
      SQ_append _ _ _ h3, SQ_append _ _ _ h2, SQ_append _ _ _ h1]
    simp only [SQ_dk, SQ_F, SQ_free_cons, SQ_nil, bq_bb]
    omega
  apply vv2_eq_one_of_drop x (by omega) (by omega)
  have hm := SG_dk_antitone u hu.1 0
  simp only [SG,SQ_dk,Nat.zero_add] at hm
  change Q 1 (MMN.word x) - Q 2 (MMN.word x) + 2 ≤
    Q 0 (MMN.word x) - Q 1 (MMN.word x)
  rw [hQ 0,hQ 1,hQ 2]
  have h01 := bq_step_le 0 u
  simp only [Nat.zero_add] at h01
  norm_num at hm ⊢
  omega

end MMN.Disj
