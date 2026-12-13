import MMNDisjImagePairs
import MMNDisjCounts

/-! Tools for separating the images of rules 1--5: runs, Dyck words, counts and speeds. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

/-! ### Runs of equal symbols -/

theorem rep_run_unique (s t : Sym) (hts : t ≠ s) (a b : ℕ) (X Y : List Sym)
    (h : List.replicate a s ++ t :: X = List.replicate b s ++ t :: Y) : a = b ∧ X = Y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b =>
      have hh := congrArg List.head? h
      simp [List.replicate_succ] at hh
      exact absurd hh hts
  | succ a ih =>
    cases b with
    | zero =>
      have hh := congrArg List.head? h
      simp [List.replicate_succ] at hh
      exact absurd hh.symm hts
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih b h
      exact ⟨by omega, h2⟩

/-- A run of zeros at the end, preceded by a one, has a determined length. -/
theorem zero_tail_unique (j j' : ℕ) (X Y : List Sym)
    (h : X ++ .one :: Z j = Y ++ .one :: Z j') : j = j' := by
  have h' : List.replicate j Sym.zero ++ Sym.one :: X.reverse =
      List.replicate j' Sym.zero ++ Sym.one :: Y.reverse := by
    have hr := congrArg List.reverse h
    simpa [Z, List.reverse_append, List.append_assoc] using hr
  exact (rep_run_unique .zero .one (by decide) j j' _ _ h').1

theorem O_snoc (a : ℕ) (ha : 1 ≤ a) : O a = O (a - 1) ++ [.one] := by
  conv_lhs => rw [show a = (a - 1) + 1 by omega]
  simp [O, List.replicate_succ']

theorem free_not_mem_dk (u : List Bool) : Sym.free ∉ dk u := by
  simp only [dk, List.mem_map, not_exists, not_and]
  intro b _; cases b <;> simp

theorem dk_inj {u v : List Bool} (h : dk u = dk v) : u = v := by
  have hi : Function.Injective (fun b : Bool => if b then Sym.one else Sym.zero) := by
    intro a b hab; cases a <;> cases b <;> simp_all
  exact (List.map_injective_iff.mpr hi) h

theorem dk_replicate_true (m : ℕ) : dk (List.replicate m true) = O m := by simp [dk, O]
theorem dk_replicate_false (m : ℕ) : dk (List.replicate m false) = Z m := by simp [dk, Z]

/-- A free run followed by a word in `dk`: a suffix starting with one lies in the `dk` part. -/
theorem free_dk_split (P H : List Sym) (m : ℕ) (q : List Bool) (hH : H.head? = some .one)
    (h : P ++ H = F m ++ dk q) : ∃ c d, q = c ++ d ∧ dk d = H := by
  rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · cases as with
    | nil => exact ⟨[], q, rfl, by simpa using h2.symm⟩
    | cons s as =>
      have hs : s ∈ F m := by rw [h1]; simp
      have hs' : s = .free := List.eq_of_mem_replicate hs
      rw [h2, hs'] at hH
      simp at hH
  · obtain ⟨l1, l2, hq, -, hl2⟩ := List.map_eq_append_iff.mp h2
    exact ⟨l1, l2, hq, hl2⟩

/-- Everything before a free that is matched by a free run is free. -/
theorem all_free_of_eq (A B T : List Sym) (m : ℕ) (hT : Sym.free ∉ T)
    (h : A ++ .free :: B = F m ++ T) : A = F A.length := by
  rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · apply List.eq_replicate_iff.mpr
    refine ⟨rfl, fun b hb => ?_⟩
    have : b ∈ F m := by rw [h1]; simp [hb]
    exact List.eq_of_mem_replicate this
  · exact absurd (by rw [h2]; simp : Sym.free ∈ T) hT

/-! ### Dyck words -/

theorem ht_all_true (E : List Bool) (h : ∀ b ∈ E, b = true) : ht E = E.length := by
  induction E with
  | nil => simp
  | cons b E ih =>
    have hb := h b (by simp)
    subst hb
    rw [ht_cons, ih (fun c hc => h c (by simp [hc]))]
    simp; ring

theorem ht_all_false (E : List Bool) (h : ∀ b ∈ E, b = false) : ht E = -(E.length : ℤ) := by
  induction E with
  | nil => simp
  | cons b E ih =>
    have hb := h b (by simp)
    subst hb
    rw [ht_cons, ih (fun c hc => h c (by simp [hc]))]
    simp

/-- A Dyck word cannot end with `1^a 0^(a-1)` unless the preceding symbol is the extra one. -/
theorem dyck_hill_tail (u c : List Bool) (hu : IsDyck u) (a : ℕ) (ha : 1 ≤ a)
    (h : true :: u = c ++ (List.replicate a true ++ List.replicate (a - 1) false)) :
    u = bb (a - 1) := by
  cases c with
  | nil =>
    rw [show a = (a - 1) + 1 by omega, List.replicate_succ] at h
    simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at h
    simpa [bb] using h
  | cons b c =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨-, h⟩ := h
    have h0 := hu.1
    have hp := hu.2 c.length
    rw [h] at h0 hp
    rw [List.take_left' rfl] at hp
    rw [ht_append, ht_append, ht_all_true _ (fun b hb => List.eq_of_mem_replicate hb),
      ht_all_false _ (fun b hb => List.eq_of_mem_replicate hb)] at h0
    simp at h0
    omega

/-- Two Dyck words, each followed by an extra zero, coincide. -/
theorem dyck_zero_unique (w w' : List Bool) (hw : IsDyck w) (hw' : IsDyck w')
    (X Y : List Sym) (h : dk w ++ .zero :: X = dk w' ++ .zero :: Y) : w = w' ∧ X = Y := by
  have key (w w' : List Bool) (hw : IsDyck w) (hw' : IsDyck w') (X Y : List Sym) (as : List Sym)
      (h1 : dk w' = dk w ++ as) (h2 : Sym.zero :: X = as ++ Sym.zero :: Y) : as = [] := by
    obtain ⟨l1, l2, he, hl1, hl2⟩ := List.map_eq_append_iff.mp h1
    have hl1' : l1 = w := dk_inj hl1
    subst hl1'
    cases l2 with
    | nil => simpa using hl2.symm
    | cons e E =>
      exfalso
      have he0 : e = false := by
        have hh := congrArg List.head? h2
        rw [← hl2] at hh
        cases e <;> simp [dk] at hh ⊢
      subst he0
      have hp := hw'.2 (l1 ++ [false]).length
      rw [he, show l1 ++ false :: E = (l1 ++ [false]) ++ E by simp, List.take_left' rfl] at hp
      rw [ht_append, hw.1] at hp
      simp at hp
  rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · have ha := key w w' hw hw' X Y as h1 h2
    subst ha
    have := dk_inj (by simpa using h1)
    exact ⟨this.symm, by simpa using h2⟩
  · have hb := key w' w hw' hw Y X bs h1 h2
    subst hb
    have := dk_inj (by simpa using h1)
    exact ⟨this, by simpa using h2.symm⟩

/-- A Dyck word that is a suffix of `1^m 0^m` is empty or the whole word. -/
theorem bb_dyck_suffix (E u : List Bool) (m : ℕ) (hu : IsDyck u) (h : E ++ u = bb m) :
    u = [] ∨ u = bb m := by
  rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · -- `E` is inside the ones
    have hE : ∀ b ∈ E, b = true := fun b hb =>
      List.eq_of_mem_replicate (by rw [h1]; simp [hb] : b ∈ List.replicate m true)
    have h0 := hu.1
    have hb := congrArg ht h
    rw [ht_append, h0, ht_all_true E hE] at hb
    have hbb : ht (bb m) = 0 := (dyck_bb m).1
    rw [hbb] at hb
    have hE0 : E = [] := List.length_eq_zero_iff.mp (by omega)
    subst hE0
    right; simpa using h
  · have hU : ∀ b ∈ u, b = false := fun b hb =>
      List.eq_of_mem_replicate (by rw [h2]; simp [hb] : b ∈ List.replicate m false)
    have h0 := hu.1
    rw [ht_all_false u hU] at h0
    left; exact List.length_eq_zero_iff.mp (by omega)

/-! ### Counts read from a free position -/

theorem good_of_free_rot (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ) (L : List Sym)
    (h : (sym x).rotate r = .free :: L) : Good (.free :: L) := by
  obtain ⟨Ds, -, hD, he⟩ := sym_cut_exists_nat x hx r L h
  rw [he]; exact good_symU Ds hD

/-- A single mountain and a free run: one glider. -/
theorem nu_single (x : Finset (Fin n)) (hx : 2 * x.card < n) (r a m : ℕ) (ha : 1 ≤ a)
    (hs : (sym x).rotate r = .free :: (F m ++ dk (bb a))) : nuV x = 1 := by
  have hg := good_of_free_rot x hx r _ hs
  have hQ (s : ℕ) : Q s (MMN.word x) = a - s := by
    rw [Q_of_symbols x r _ hs hg (by simp), SQ_free_cons, SQ_append _ _ _ (good_F m), SQ_F,
      SQ_dk, bq_bb]
    simp
  change Q 0 (MMN.word x) - Q 1 (MMN.word x) = 1
  rw [hQ, hQ]; omega

/-- A displayed block right after a free bounds the least speed. -/
theorem v1_le_block (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ) (w : List Bool)
    (hw : Dp w) (R : List Sym) (hs : (sym x).rotate r = .free :: (dk w ++ R)) :
    vv x 1 ≤ hgt w := by
  have hg := good_of_free_rot x hx r _ hs
  have hg' : Good (dk w ++ R) := (good_free_cons _).mp hg
  have hR : Good R := (good_split (dk w) R hg' (by rw [sh_dk]; exact hw.1.1)).2
  apply height_at_least_min x hx w hw R hR
  intro s
  rw [Q_of_symbols x r _ hs hg (by simp), SQ_free_cons, SQ_append _ _ _ (good_dk w hw.1), SQ_dk]

/-- `- 1 0` forces the least speed to be one. -/
theorem v1_free10 (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ) (R : List Sym)
    (hs : (sym x).rotate r = .free :: .one :: .zero :: R) : vv x 1 ≤ 1 := by
  have h := v1_le_block x hx r (bb 1) (bb_dp 1 (by omega)) R (by simpa [bb, dk] using hs)
  simpa using h

/-! ### Speeds from the gap counts -/

theorem asc_count (x : Finset (Fin n)) (hx : 2 * x.card < n) (s : ℕ) :
    (asc (Vl (MMN.word x))).countP (fun v => decide (s < v)) = gap (MMN.word x) s := by
  have hc := List.Perm.countP_eq (fun v => decide (s < v))
    (List.mergeSort_perm (Vl (MMN.word x)) (fun a b => decide (a ≤ b)))
  change (asc (Vl (MMN.word x))).countP _ = _ at hc
  rw [hc]
  exact Vl_count_gt _ (gap_antitone x hx) s

/-- Exactly two speeds up to `m`, at most one below `m`: then `v₂ = m < v₃`. -/
theorem v23_of_gaps (x : Finset (Fin n)) (hx : 2 * x.card < n) (m : ℕ) (hm : 1 ≤ m)
    (hN : 3 ≤ nuV x) (h1 : nuV x ≤ gap (MMN.word x) (m - 1) + 1)
    (h2 : gap (MMN.word x) m + 2 = nuV x) : V23 x ∧ vv x 2 = m := by
  have hlen : (asc (Vl (MMN.word x))).length = nuV x := by simp [asc, nuV]
  have e2 := asc_vv x hx 1 (by omega)
  have e3 := asc_vv x hx 2 (by omega)
  have hp : (asc (Vl (MMN.word x))).Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have c1 := asc_count x hx (m - 1)
  have c2 := asc_count x hx m
  cases he : asc (Vl (MMN.word x)) with
  | nil => simp [he] at hlen; omega
  | cons a as =>
    cases as with
    | nil => simp [he] at hlen; omega
    | cons b bs =>
      cases bs with
      | nil => simp [he] at hlen; omega
      | cons c cs =>
        rw [he] at hp hlen c1 c2 e2 e3
        simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd] at e2 e3
        have hab : a ≤ b := (List.pairwise_cons.mp hp).1 b (by simp)
        have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
        have hcd : ∀ d ∈ cs, c ≤ d := (List.pairwise_cons.mp
          (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1
        simp only [List.length_cons] at hlen
        simp only [List.countP_cons, decide_eq_true_eq] at c1 c2
        have k1 := List.countP_le_length (p := fun v => decide (m - 1 < v)) (l := cs)
        have k2 := List.countP_le_length (p := fun v => decide (m < v)) (l := cs)
        have hbm : b ≤ m := by
          by_contra hh
          have hall : cs.countP (fun v => decide (m < v)) = cs.length :=
            List.countP_eq_length.mpr (fun d hd => by have := hcd d hd; simp; omega)
          split_ifs at c2 <;> omega
        have hcm : m < c := by
          by_contra hh
          split_ifs at c2 <;> omega
        have hmb : m ≤ b := by
          by_contra hh
          split_ifs at c1 <;> omega
        refine ⟨⟨hN, ?_⟩, ?_⟩
        · rw [← e2, ← e3]; omega
        · rw [← e2]; omega

/-- Below the second speed at most one speed is small. -/
theorem gap_below_second (x : Finset (Fin n)) (hx : 2 * x.card < n) (h2 : 2 ≤ nuV x)
    (s : ℕ) (hs : s < vv x 2) : nuV x ≤ gap (MMN.word x) s + 1 := by
  have hlen : (asc (Vl (MMN.word x))).length = nuV x := by simp [asc, nuV]
  have e2 := asc_vv x hx 1 (by omega)
  have hp : (asc (Vl (MMN.word x))).Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have c := asc_count x hx s
  cases he : asc (Vl (MMN.word x)) with
  | nil => simp [he] at hlen; omega
  | cons a as =>
    cases as with
    | nil => simp [he] at hlen; omega
    | cons b bs =>
      rw [he] at hp hlen c e2
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd] at e2
      have hbd : ∀ d ∈ bs, b ≤ d := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1
      have hall : bs.countP (fun v => decide (s < v)) = bs.length :=
        List.countP_eq_length.mpr (fun d hd => by have := hbd d hd; simp; omega)
      simp only [List.length_cons] at hlen
      simp only [List.countP_cons, decide_eq_true_eq] at c
      split_ifs at c <;> omega

/-- From the least speed on, at least one speed is small. -/
theorem gap_from_first (x : Finset (Fin n)) (hx : 2 * x.card < n) (h1 : 1 ≤ nuV x)
    (s : ℕ) (hs : vv x 1 ≤ s) : gap (MMN.word x) s + 1 ≤ nuV x := by
  have hlen : (asc (Vl (MMN.word x))).length = nuV x := by simp [asc, nuV]
  have e1 := asc_vv x hx 0 (by omega)
  have c := asc_count x hx s
  cases he : asc (Vl (MMN.word x)) with
  | nil => simp [he] at hlen; omega
  | cons a as =>
    rw [he] at hlen c e1
    simp only [List.getD_cons_zero, Nat.reduceAdd] at e1
    have k := List.countP_le_length (p := fun v => decide (s < v)) (l := as)
    simp only [List.length_cons] at hlen
    simp only [List.countP_cons, decide_eq_true_eq] at c
    split_ifs at c <;> omega

/-- The gap form of a count relation. -/
theorem gap_of_Q (x y : Finset (Fin n)) (A B : ℕ)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ A then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ B then 1 else 0)) (s : ℕ) :
    gap (MMN.word y) s + (if s = A then 1 else 0) =
      gap (MMN.word x) s + (if s = B then 1 else 0) := by
  have h0 := hQ s
  have h1 := hQ (s + 1)
  have my := Q_step_le (MMN.word y) s
  have mx := Q_step_le (MMN.word x) s
  simp only [gap]
  split_ifs at h0 h1 ⊢ <;> omega

end MMN.Disj
