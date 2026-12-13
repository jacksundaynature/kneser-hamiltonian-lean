import MMNRules
import MMNGlue
import MMNTop
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem pat_index (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (h : Pat i p x) :
    1 ≤ i ∧ i ≤ 9 := by
  unfold Pat at h
  split at h <;> simp_all
theorem rel_pat (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel i v p x y) : Pat i p x := by
  unfold MMN.Rules.Rel at h
  split at h <;> simp_all only [Pat] <;> aesop
theorem marked_replicate (x : Finset (Fin n)) (p : Fin n) (r m : ℕ)
    (A B : List Sym) (s : Sym)
    (he : (sym x).rotate r = A ++ List.replicate m s ++ B)
    (hp : hits p r A.length (A.length + m)) : symAt x p = s := by
  obtain ⟨j, hj0, hj, hp⟩ := hp
  have hget := symbol_get x r _ he j (by simp; omega)
  rw [hp] at hget
  rw [List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by omega)] at hget
  simpa using hget
theorem pat_symbol (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (h : Pat i p x) :
    symAt x p = if i = 1 then .free else if i ≤ 3 then .zero else .one := by
  obtain ⟨hil, hiu⟩ := pat_index i p x h
  interval_cases i <;> simp only [Pat] at h <;> simp only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff]
  · obtain ⟨r, u, -, -, hs, hp⟩ := h
    exact marked_replicate x p r 1 (dk u) (.one :: .zero :: F (ell x - 1)) _ (by simpa using hs) (by simpa [dk] using hp)
  · obtain ⟨r, a, t, -, ha, hs, hp, _⟩ := h
    rw [← dk_bb_pos a ha, dk_bb] at hs
    exact marked_replicate x p r a (O a) (F 3 ++ t) _ (by simpa [Z] using hs) (by simpa [O, two_mul] using hp)
  · obtain ⟨r, a, c, w, t, -, ha, hs, hp, _⟩ := h
    rw [← dk_bb_pos a ha, dk_bb] at hs
    exact marked_replicate x p r a (O a) (F c ++ [.free] ++ dk w ++ [.free] ++ t) _ (by simpa [Z] using hs) (by simpa [O, two_mul] using hp)
  · obtain ⟨r, a, c, t, -, ha, hs, hp, _⟩ := h
    rw [← dk_bb_pos a ha, dk_bb] at hs
    exact marked_replicate x p r a [] (Z a ++ F 3 ++ F c ++ t) _ (by simpa [O] using hs) (by simpa using hp)
  · obtain ⟨r, u, a, c, w, t, -, -, ha, hs, hp, _⟩ := h
    refine marked_replicate x p r a (dk u) (Z a ++ F c ++ [.free] ++ dk w ++ [.free] ++ t) _ ?_ (by simpa [dk] using hp)
    have := dk_bb_pos a ha
    simp only [dk_bb, O, List.append_assoc] at this ⊢
    rw [← List.append_assoc (List.replicate a _) (Z a), this]
    simpa [O] using hs
  · obtain ⟨r, b, w, t, -, hb, hs, hp, _⟩ := h
    rw [← dk_bb_pos b hb] at hs
    exact marked_replicate x p r 1 (dk (bb b)) (.zero :: .free :: (dk w ++ .free :: t)) _ (by simpa using hs) (by simpa [dk, bb, two_mul] using hp)
  · obtain ⟨r, c, b, e, w, t, -, hs, hp, _⟩ := h
    exact marked_replicate x p r 1 [] (.zero :: (F c ++ [.free] ++ O b ++ Z b ++ F e ++ [.free] ++ dk w ++ [.free] ++ t)) _ (by simpa using hs) hp
  · obtain ⟨r, u, c, b, e, -, -, -, hs, hp, _⟩ := h
    exact marked_replicate x p r 1 (dk u) (.zero :: .free :: (F c ++ [.one] ++ O (b-1) ++ Z (b-1) ++ [.zero] ++ F e ++ [.free])) _ (by simpa using hs) (by simpa [dk] using hp)
  · obtain ⟨r, u, c, e, -, -, hs, hp, _⟩ := h
    exact marked_replicate x p r 1 (dk u) (.zero :: (F c ++ F 3 ++ [.one, .zero] ++ F e ++ [.free])) _ (by simpa using hs) (by simpa [dk] using hp)
theorem not_pat2_pat3 (p : Fin n) (x : Finset (Fin n))
    (h2 : Pat 2 p x) (h3 : Pat 3 p x) : False := by
  obtain ⟨r, a, t, hr, ha, hs, hp, hv, hav, heven⟩ := h2
  obtain ⟨r', a', c, w, t', hr', ha', hs', hp', hav', heven', hc, hw⟩ := h3
  have haa : a' = a := hav'.trans hav.symm
  clear hav'
  subst a'
  have hS : (sym x).rotate r = dk (bb a) ++ .free :: .free :: .free :: t := by
    simpa [dk_bb_pos a ha, F, List.append_assoc] using hs
  have hS' : (sym x).rotate r' = dk (bb a) ++ .free :: (F c ++ dk w ++ .free :: t') := by
    simpa [dk_bb_pos a ha, List.append_assoc, F_cons_append] using hs'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hrr := mountain_anchor x p r r' a _ _ hr hr' hS hS' j j' hj hj' hp hp'
  subst r'
  have ht : .free :: .free :: t = F c ++ dk w ++ .free :: t' := by
    simpa using List.append_cancel_left (hS.symm.trans hS')
  have hhead : (dk w ++ .free :: t').head? = some .one := by
    rw [List.head?_append, dk_head_one w hw]; rfl
  interval_cases c
  · have hh := congrArg List.head? ht
    simp [F, hhead] at hh
  · have hh := congrArg (fun L : List Sym => L.tail.head?) ht
    simp [F, hhead] at hh
theorem dom_disjoint_reduction (i j : ℕ) (p : Fin n) (x : Finset (Fin n))
    (hi : Pat i p x) (hj : Pat j p x) : i = j ∨ (4 ≤ i ∧ 4 ≤ j) := by
  obtain ⟨hil, hiu⟩ := pat_index i p x hi
  obtain ⟨hjl, hju⟩ := pat_index j p x hj
  have he := (pat_symbol i p x hi).symm.trans (pat_symbol j p x hj)
  by_cases h : i = j
  · exact Or.inl h
  right
  by_contra hh
  have hb : i ≤ 3 ∨ j ≤ 3 := by omega
  interval_cases i <;> interval_cases j <;> simp_all
  all_goals first | exact not_pat2_pat3 p x hi hj | exact not_pat2_pat3 p x hj hi
theorem zero_run_unique (a b : ℕ) (X Y : List Sym)
    (h : Z a ++ .free :: X = Z b ++ .free :: Y) : a = b ∧ X = Y := by
  induction a generalizing b <;> cases b <;> simp_all [Z, List.replicate_succ]
theorem rotate_marked_hill (x : Finset (Fin n)) (p : Fin n) (r a j : ℕ)
    (U B : List Sym) (hj : j < a)
    (hs : (sym x).rotate r = U ++ dk (bb a) ++ .free :: B)
    (hp : ((r + U.length + j : ℕ) : Fin n) = p) :
    (sym x).rotate p.val = O (a-j) ++ Z a ++ .free :: (B ++ U ++ O j) := by
  have ho : O a = O j ++ O (a-j) := by
    simp only [O, ← List.replicate_add]; congr 1; omega
  have hs' : (sym x).rotate r = (U ++ O j) ++
      (O (a-j) ++ Z a ++ .free :: B) := by
    simpa only [dk_bb, ho, List.append_assoc] using hs
  have hh := rotate_after_prefix x r (U ++ O j) _ hs'
  have hi : (r + (U ++ O j).length) % n = p.val := by
    have := congrArg Fin.val hp
    simpa only [Fin.val_natCast, List.length_append, O, List.length_replicate, Nat.add_assoc] using this
  rw [hi] at hh
  simpa [List.append_assoc] using hh
theorem marked_hill_unique (x : Finset (Fin n)) (p : Fin n)
    (r r' a a' j j' : ℕ) (U U' B B' : List Sym)
    (hj : j < a) (hj' : j' < a')
    (hs : (sym x).rotate r = U ++ dk (bb a) ++ .free :: B)
    (hs' : (sym x).rotate r' = U' ++ dk (bb a') ++ .free :: B')
    (hp : ((r + U.length + j : ℕ) : Fin n) = p)
    (hp' : ((r' + U'.length + j' : ℕ) : Fin n) = p) :
    a = a' ∧ j = j' ∧ B ++ U = B' ++ U' := by
  have hh := (rotate_marked_hill x p r a j U B hj hs hp).symm.trans
    (rotate_marked_hill x p r' a' j' U' B' hj' hs' hp')
  obtain ⟨a, rfl⟩ : ∃ k, a = k+1 := ⟨a-1, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ k, a' = k+1 := ⟨a'-1, by omega⟩
  obtain ⟨hd, ht⟩ := one_run_unique (a+1-j) (a'+1-j') _ _
    (by simpa [Z, List.replicate_succ, List.append_assoc] using hh)
  obtain ⟨rfl, hb⟩ := zero_run_unique a a' _ _ (by simpa [Z, List.append_assoc] using ht)
  obtain rfl : j = j' := by omega
  exact ⟨rfl, rfl, List.append_cancel_right (by simpa only [List.append_assoc] using hb)⟩
def Hill (x : Finset (Fin n)) (p : Fin n) (u : List Bool) (a : ℕ) (B : List Sym) : Prop :=
  ∃ r j, j < a ∧ (sym x).rotate r = dk u ++ dk (bb a) ++ .free :: B ∧
    ((r + u.length + j : ℕ) : Fin n) = p
theorem Hill.unique {x : Finset (Fin n)} {p : Fin n} {u u' : List Bool}
    {a a' : ℕ} {B B' : List Sym} (h : Hill x p u a B) (h' : Hill x p u' a' B') :
    a = a' ∧ B ++ dk u = B' ++ dk u' := by
  obtain ⟨r,j,hj,hs,hp⟩ := h
  obtain ⟨r',j',hj',hs',hp'⟩ := h'
  obtain ⟨ha,_,ht⟩ := marked_hill_unique x p r r' a a' j j' (dk u) (dk u') B B'
    hj hj' hs hs' (by simpa [dk_length] using hp) (by simpa [dk_length] using hp')
  exact ⟨ha,ht⟩
theorem hill_of_hits (x : Finset (Fin n)) (p : Fin n) (r a : ℕ)
    (u : List Bool) (B : List Sym)
    (hs : (sym x).rotate r = dk u ++ dk (bb a) ++ .free :: B)
    (hp : hits p r u.length (u.length+a)) : Hill x p u a B := by
  obtain ⟨j,hj0,hj,hp⟩ := hp
  exact ⟨r,j-u.length,by omega,hs,by convert hp using 2 <;> omega⟩
def Tail (c : ℕ) (w : List Bool) (t : List Sym) := F c ++ dk w ++ .free :: t
theorem tail_unique (c c' : ℕ) (w w' : List Bool) (t t' : List Sym)
    (hw : Dp w) (hw' : Dp w') (he : Tail c w t = Tail c' w' t') :
    c = c' ∧ w = w' ∧ t = t' := by
  have head (D : List Bool) (hD : Dp D) (T : List Sym) :
      (dk D ++ .free :: T).head? = some .one := by
    rw [List.head?_append, dk_head_one D hD]; rfl
  obtain ⟨hc,he⟩ := free_run_unique c c' _ _ (head w hw t) (head w' hw' t')
    (by simpa only [Tail, List.append_assoc] using he)
  obtain ⟨hw,ht⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) he
  exact ⟨hc,dk_injective hw,ht⟩
theorem tail_append (c : ℕ) (w : List Bool) (t U : List Sym) :
    Tail c w t ++ U = Tail c w (t ++ U) := by simp [Tail, List.append_assoc]
theorem hill4 {p : Fin n} {x : Finset (Fin n)} {r a c : ℕ} {t : List Sym}
    (h : pat4 p x r a c t) : Hill x p [] a (F 2 ++ F c ++ t) := by
  apply hill_of_hits x p r a []
  · simpa [dk_bb_pos a h.2.1, F, List.append_assoc] using h.2.2.1
  · simpa using h.2.2.2.1
theorem hill5 {p : Fin n} {x : Finset (Fin n)} {r a c : ℕ} {u w : List Bool} {t : List Sym}
    (h : pat5 p x r u a c w t) : Hill x p u a (Tail c w t) := by
  apply hill_of_hits x p r a u
  · simpa [Tail, dk_bb_pos a h.2.2.1, List.append_assoc, F_cons_append] using h.2.2.2.1
  · exact h.2.2.2.2.1
theorem hill6 {p : Fin n} {x : Finset (Fin n)} {r b : ℕ} {w : List Bool} {t : List Sym}
    (h : pat6 p x r b w t) : Hill x p (bb b) 1 (Tail 0 w t) := by
  apply hill_of_hits x p r 1 (bb b)
  · simpa only [Tail, dk_bb_pos b h.2.1, show dk (bb 1) = [.one,.zero] by rfl, F, List.replicate_zero, List.nil_append, List.append_assoc, List.cons_append] using h.2.2.1
  · simpa [bb, two_mul] using h.2.2.2.1
theorem hill7 {p : Fin n} {x : Finset (Fin n)} {r c b e : ℕ} {w : List Bool} {t : List Sym}
    (h : pat7 p x r c b e w t) : Hill x p [] 1 (Tail c (bb b) (Tail e w t)) := by
  apply hill_of_hits x p r 1 []
  · simpa [Tail, dk_bb, O, Z, List.append_assoc, F_cons_append] using h.2.1
  · simpa using h.2.2.1
theorem hill8 {p : Fin n} {x : Finset (Fin n)} {r c b e : ℕ} {u : List Bool}
    (h : pat8 p x r u c b e) : Hill x p u 1 (Tail c (bb b) (F e)) := by
  apply hill_of_hits x p r 1 u
  · simpa only [Tail, dk_bb_pos b h.2.2.1, show dk (bb 1) = [.one,.zero] by rfl, List.append_assoc, List.cons_append, List.nil_append, F_snoc] using h.2.2.2.1
  · exact h.2.2.2.2.1
theorem hill9 {p : Fin n} {x : Finset (Fin n)} {r c e : ℕ} {u : List Bool}
    (h : pat9 p x r u c e) : Hill x p u 1 (Tail (c+2) (bb 1) (F e)) := by
  apply hill_of_hits x p r 1 u
  · simpa [Tail, dk, bb, List.append_assoc, free_three, F_snoc] using h.2.2.1
  · exact h.2.2.2.1
theorem terminal_dk_unique (u v : List Bool) (A B : List Sym)
    (hA : A.getLast? = some .free) (hB : B.getLast? = some .free)
    (h : A ++ dk u = B ++ dk v) : u = v := by
  obtain ⟨A', ha⟩ := List.getLast?_eq_some_iff.mp hA
  obtain ⟨B', hb⟩ := List.getLast?_eq_some_iff.mp hB
  have hh := congrArg List.reverse h
  rw [ha,hb] at hh
  have he : (dk u).reverse ++ .free :: A'.reverse = (dk v).reverse ++ .free :: B'.reverse := by
    simpa using hh
  have hd := (delimiter_unique _ _ _ _ (by simpa using free_not_mem_dk u)
    (by simpa using free_not_mem_dk v) he).1
  apply dk_injective
  simpa using congrArg List.reverse hd
theorem tail_last (c : ℕ) (w : List Bool) (t : List Sym) (ht : EndsF t) :
    (Tail c w t).getLast? = some .free := by
  simpa [Tail, List.append_assoc] using last_free_of_EndsF (F c ++ dk w) t ht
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
theorem bb_dp (b : ℕ) (hb : 0 < b) : Dp (bb b) :=
  ⟨dyck_bb b, by simp only [ne_eq,bb_eq_nil]; omega⟩
theorem five_excludes_tail {p : Fin n} {x : Finset (Fin n)}
    {r a c d b : ℕ} {u w U : List Bool} {t T : List Sym}
    (h5 : pat5 p x r u a c w t) (hH : Hill x p U 1 (Tail d (bb b) T))
    (hb : 0 < b) (hv : V23 x) (hbv : b = vv x 2) (hbc : 2 ≤ b ∨ 1 ≤ d) : False := by
  obtain ⟨ha,he⟩ := (hill5 h5).unique hH
  obtain ⟨hc,hw,_⟩ := tail_unique c d w (bb b) (t ++ dk u) (T ++ dk U)
    h5.2.2.2.2.2.1 (bb_dp b hb) (by simpa only [tail_append] using he)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hex⟩ := h5
  rcases hex with hex | ⟨hc0,hw1⟩
  · exact hex ⟨ha,hv,hw.trans (congrArg bb hbv)⟩
  · have hl := congrArg List.length (hw.symm.trans hw1)
    simp only [bb,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at hl
    omega
theorem six_excludes_tail {p : Fin n} {x : Finset (Fin n)}
    {r b d b' : ℕ} {w U : List Bool} {t T : List Sym}
    (hn : 2*x.card+3 ≤ n) (h6 : pat6 p x r b w t)
    (hH : Hill x p U 1 (Tail d (bb b') T)) (hb' : 0 < b') (hbb : b' ≤ b) : False := by
  obtain ⟨_,he⟩ := (hill6 h6).unique hH
  obtain ⟨_,hw,_⟩ := tail_unique 0 d w (bb b') (t ++ dk (bb b)) (T ++ dk U)
    h6.2.2.2.2.1 (bb_dp b' hb') (by simpa only [tail_append] using he)
  obtain ⟨ht,hQ⟩ := source6 p x hn r b w t h6
  obtain ⟨_,_,_,_,hwd,_,hv,hbv⟩ := h6
  have hh := height_at_least_third x (by omega) hv b hbv w hwd t ht hQ
  rw [hw,height_bb] at hh
  have := hv.2
  omega
theorem tail_ne_free_dk (e e' : ℕ) (w U : List Bool) (t : List Sym)
    (hw : Dp w) (hU : Dp U) : Tail e w t ≠ F e' ++ dk U := by
  intro he
  have head (D : List Bool) (hD : Dp D) (T : List Sym) :
      (dk D ++ T).head? = some .one := by rw [List.head?_append, dk_head_one D hD]; rfl
  obtain ⟨_,he⟩ := free_run_unique e e' (dk w ++ .free :: t) (dk U)
    (head w hw _) (dk_head_one U hU) (by simpa [Tail,List.append_assoc] using he)
  exact free_not_mem_dk U (by rw [← he]; simp)
theorem seven_excludes_terminal {p : Fin n} {x : Finset (Fin n)}
    {r c b e d b' e' : ℕ} {w U : List Bool} {t : List Sym}
    (hn : 2*x.card+3 ≤ n) (h7 : pat7 p x r c b e w t)
    (hH : Hill x p U 1 (Tail d (bb b') (F e')))
    (hb' : 0 < b') (hU : Dp U) : False := by
  obtain ⟨_,he⟩ := (hill7 h7).unique hH
  have hb : 0 < b := by
    rw [h7.2.2.2.2.2.1]; exact vv2_pos x (by omega) h7.2.2.2.2.1
  obtain ⟨_,_,ht⟩ := tail_unique c d (bb b) (bb b') (Tail e w t) (F e' ++ dk U)
    (bb_dp b hb) (bb_dp b' hb') (by simpa only [dk_nil,List.append_nil,tail_append] using he)
  exact tail_ne_free_dk e e' w U t h7.2.2.2.1 hU ht
theorem free_prefix_le (m d : ℕ) (X Y : List Sym) (hy : Y.head? = some .one)
    (he : F m ++ X = F d ++ Y) : m ≤ d := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    cases d with
    | zero =>
      have hh := congrArg List.head? he
      simp [F,List.replicate_succ,hy] at hh
    | succ d =>
      have hh : F m ++ X = F d ++ Y := by simpa [F,List.replicate_succ] using he
      have := ih d hh
      omega
theorem four_excludes_tail {p : Fin n} {x : Finset (Fin n)}
    {r a c a' d : ℕ} {u w : List Bool} {t T : List Sym}
    (hn : 2*x.card+3 ≤ n) (h4 : pat4 p x r a c t)
    (hH : Hill x p u a' (Tail d w T)) (hw : Dp w)
    (hac : a' = 1 ∨ d ≤ 1) : False := by
  obtain ⟨ha,he⟩ := (hill4 h4).unique hH
  have hm : c+2 ≤ d := by
    apply free_prefix_le (c+2) d t (dk w ++ .free :: (T ++ dk u))
      (by rw [List.head?_append,dk_head_one w hw]; rfl)
    simpa only [dk_nil,List.append_nil,tail_append,Tail,F,← List.replicate_add,
      Nat.add_comm 2 c,List.append_assoc,List.cons_append] using he
  have ha1 : a = 1 := by omega
  have hc := h4.2.2.2.2.2.2.2
  have hce : c = ell x - 3 := by omega
  have hf := free_count_of_hill (by omega : 2*x.card < n) dyck_nil (hill4 h4)
  obtain ⟨s,j,hj,hs,hp⟩ := hH
  have hc := congrArg (List.count Sym.free) hs
  have hcrot := (List.rotate_perm (sym x) s).count_eq Sym.free
  have cz (v : List Bool) : (dk v).count .free = 0 := List.count_eq_zero.mpr (free_not_mem_dk v)
  rw [hcrot,hf] at hc
  simp only [Tail,List.count_append,List.count_cons,cz,F,List.count_replicate_self,
    beq_self_eq_true,ite_true,Nat.zero_add,Nat.add_zero] at hc
  have hell : 3 ≤ ell x := by unfold ell; omega
  omega
theorem dom_odd_proved (i j : ℕ) (p : Fin n) (x : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (hi4 : 4 ≤ i) (hj4 : 4 ≤ j)
    (hi : Pat i p x) (hj : Pat j p x) : i = j := by
  have hi9 := (pat_index i p x hi).2
  have hj9 := (pat_index j p x hj).2
  wlog hij : i < j
  · by_cases he : i = j
    · exact he
    · exact (this j i p x hn hj4 hi4 hj hi hj9 hi9 (by omega)).symm
  exfalso
  interval_cases i <;> interval_cases j <;> try omega
  · obtain ⟨_,_,_,_,h4⟩ := hi; obtain ⟨_,_,_,_,_,_,h5⟩ := hj
    exact four_excludes_tail hn h4 (hill5 h5) h5.2.2.2.2.2.1 h5.2.2.2.2.2.2.2.2.2.1
  · obtain ⟨_,_,_,_,h4⟩ := hi; obtain ⟨_,_,_,_,h6⟩ := hj
    exact four_excludes_tail hn h4 (hill6 h6) h6.2.2.2.2.1 (.inl rfl)
  · obtain ⟨_,_,_,_,h4⟩ := hi; obtain ⟨_,_,b,_,_,_,h7⟩ := hj
    exact four_excludes_tail hn h4 (hill7 h7) (bb_dp b (h7.2.2.2.2.2.1 ▸ vv2_pos x (by omega) h7.2.2.2.2.1)) (.inl rfl)
  · obtain ⟨_,_,_,_,h4⟩ := hi; obtain ⟨_,_,_,b,_,h8⟩ := hj
    exact four_excludes_tail hn h4 (hill8 h8) (bb_dp b h8.2.2.1) (.inl rfl)
  · obtain ⟨_,_,_,_,h4⟩ := hi; obtain ⟨_,_,_,_,h9⟩ := hj
    exact four_excludes_tail hn h4 (hill9 h9) (bb_dp 1 (by omega)) (.inl rfl)
  · obtain ⟨r,u,a,c,w,t,h5⟩ := hi; obtain ⟨s,b,v,T,h6⟩ := hj
    obtain ⟨ha,he⟩ := (hill5 h5).unique (hill6 h6)
    have hlast := terminal_dk_unique u (bb b) _ _ (tail_last c w t h5.2.2.2.2.2.2.1) (tail_last 0 v T h6.2.2.2.2.2.1) he
    obtain ⟨hc,_,_⟩ := tail_unique c 0 w v (t ++ dk u) (T ++ dk (bb b))
      h5.2.2.2.2.2.1 h6.2.2.2.2.1 (by simpa only [tail_append] using he)
    exact h5.2.2.2.2.2.2.2.2.2.2.1 ⟨ha,hc,h6.2.2.2.2.2.2.1,hlast.trans (congrArg bb h6.2.2.2.2.2.2.2)⟩
  · obtain ⟨_,_,_,_,_,_,h5⟩ := hi; obtain ⟨_,_,_,_,_,_,h7⟩ := hj
    have hH := hill7 h7
    obtain ⟨_,_,_,_,hv,hb,hbc⟩ := h7
    exact five_excludes_tail h5 (hH) (hb ▸ vv2_pos x (by omega) hv) hv hb hbc
  · obtain ⟨_,_,_,_,_,_,h5⟩ := hi; obtain ⟨_,_,_,_,_,h8⟩ := hj
    have hH := hill8 h8
    obtain ⟨_,_,hb,_,_,hv,hbv,hbc⟩ := h8
    exact five_excludes_tail h5 hH (by omega) hv hbv (by omega)
  · obtain ⟨_,_,_,_,_,_,h5⟩ := hi; obtain ⟨_,_,_,_,h9⟩ := hj
    have hb := pat9_vv2 hn h9
    have hH := hill9 h9
    obtain ⟨_,_,_,_,hnu,hv3⟩ := h9
    exact five_excludes_tail h5 hH (by omega) ⟨hnu,by omega⟩ hb.symm (by omega)
  · obtain ⟨_,_,_,_,h6⟩ := hi; obtain ⟨_,_,_,_,_,_,h7⟩ := hj
    have hH := hill7 h7
    obtain ⟨_,_,_,_,hv,hb',_⟩ := h7
    exact six_excludes_tail hn h6 hH (hb' ▸ vv2_pos x (by omega) hv) (by have := h6.2.2.2.2.2.2.2; omega)
  · obtain ⟨_,_,_,_,h6⟩ := hi; obtain ⟨_,_,_,_,_,h8⟩ := hj
    have hH := hill8 h8
    obtain ⟨_,_,hb',_,_,_,hbv',_⟩ := h8
    exact six_excludes_tail hn h6 hH (by omega) (by have := h6.2.2.2.2.2.2.2; omega)
  · obtain ⟨_,_,_,_,h6⟩ := hi; obtain ⟨_,_,_,_,h9⟩ := hj
    exact six_excludes_tail hn h6 (hill9 h9) (by omega) h6.2.1
  · obtain ⟨_,_,_,_,_,_,h7⟩ := hi; obtain ⟨_,_,_,_,_,h8⟩ := hj
    exact seven_excludes_terminal hn h7 (hill8 h8) (by have := h8.2.2.1; omega) h8.2.1
  · obtain ⟨_,_,_,_,_,_,h7⟩ := hi; obtain ⟨_,_,_,_,h9⟩ := hj
    exact seven_excludes_terminal hn h7 (hill9 h9) (by omega) h9.2.1
  · obtain ⟨_,u,c,b,e,h8⟩ := hi; obtain ⟨_,U,d,e',h9⟩ := hj
    obtain ⟨_,he⟩ := (hill8 h8).unique (hill9 h9)
    have hb := h8.2.2.1
    obtain ⟨hc,hw,_⟩ := tail_unique c (d+2) (bb b) (bb 1) (F e ++ dk u) (F e' ++ dk U)
      (bb_dp b (by omega)) (bb_dp 1 (by omega)) (by simpa only [tail_append] using he)
    have hl := congrArg List.length hw
    simp only [bb,List.length_append,List.length_replicate] at hl
    have := h8.2.2.2.2.2.2.2
    omega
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
    · simp [sgn, ho d h]
      split_ifs <;> omega
    · have hh := hz (d-a) (by omega)
      rw [show a+(d-a)=d by omega] at hh
      simp [sgn,hh]
      split_ifs <;> omega
theorem mountain_zeros_matched (x : Finset (Fin n)) (st : Fin n) (a : ℕ)
    (ho : ∀ j < a, st + (j : Fin n) ∈ x)
    (hz : ∀ j < a, st + ((a+j : ℕ) : Fin n) ∉ x) :
    ∀ j < a, st + ((a+j : ℕ) : Fin n) ∈ fac x := by
  intro j hj
  have hc (k m : ℕ) (h : a-1-j+k = m) : st + ((a-1-j : ℕ) : Fin n) + (k : Fin n) = st + (m : Fin n) := by
    rw [← h]; push_cast; ring
  have hw := mountain_wsum x (st + ((a-1-j : ℕ) : Fin n)) (j+1)
    (fun k hk => by rw [hc k _ rfl]; exact ho _ (by omega))
    (fun k hk => by rw [hc (j+1+k) (a+k) (by omega)]; exact hz k (by omega))
  have hr : ret x (st + ((a-1-j : ℕ) : Fin n)) = 2*(j+1) := by
    apply ret_eq_of _ _ _ (by omega)
    · rw [hw _ le_rfl]; split_ifs <;> push_cast <;> omega
    · intro d hd hd'
      rw [hw _ (by omega)]; split_ifs <;> push_cast <;> omega
  refine Finset.mem_image.mpr ⟨_, ho (a-1-j) (by omega), ?_⟩
  simp only [mate, hr]
  exact hc (2*(j+1)-1) (a+j) (by omega)
theorem mountain_symbol_prefix (x : Finset (Fin n)) (st : Fin n) (a : ℕ)
    (hn : 2*x.card+3 ≤ n)
    (ho : ∀ j < a, st + (j : Fin n) ∈ x)
    (hz : ∀ j < a, st + ((a+j : ℕ) : Fin n) ∉ x)
    (hf : st + ((2*a : ℕ) : Fin n) ∉ x)
    (hff : st + ((2*a : ℕ) : Fin n) ∉ fac x) :
    ∃ T, (sym x).rotate st.val = dk (bb a) ++ .free :: T ∧ Good T := by
  have ha : a < n := by
    by_contra
    exact hf (by simpa [fin_cast_mod] using ho (2*a % n) ((Nat.mod_lt _ (NeZero.pos n)).trans_le (by omega)))
  have hc : a ≤ x.card := by
    simpa using Finset.card_le_card_of_injOn (s := Finset.range a) (fun j : ℕ => st + (j : Fin n))
      (fun j hj => ho j (by simpa using hj)) (fun i hi j hj he => by
        simp at hi hj
        simpa [Nat.mod_eq_of_lt (hi.trans ha), Nat.mod_eq_of_lt (hj.trans ha)] using congrArg Fin.val (add_left_cancel he))
  have hzero := mountain_zeros_matched x st a ho hz
  let S := (sym x).rotate st.val
  have htake : S.take (2*a+1) = dk (bb a) ++ [.free] := by
    apply List.ext_getElem
    · simp [S, dk, bb]; omega
    · intro j hj _
      simp only [List.length_take, S, List.length_rotate, sym_length] at hj
      rw [List.getElem_take, ← symbol_get x st.val S rfl j (by simp [S]; omega)]
      simp only [Nat.cast_add, Fin.cast_val_eq_self, dk_bb]
      by_cases hja : j < a
      · simp [(symAt_one x _).mpr (ho j hja), O, Z, List.getElem_append_left, hja]
      by_cases hjb : j < 2*a
      · have := (symAt_zero x _).mpr ⟨hz (j-a) (by omega), hzero (j-a) (by omega)⟩
        rw [show a+(j-a)=j by omega] at this
        rw [this, List.getElem_append_left (by simp [O,Z]; omega), List.getElem_append_right (by simp [O]; omega)]
        simp [Z]
      · obtain rfl : j = 2*a := by omega
        rw [(symAt_free x _).mpr ⟨hf,hff⟩, List.getElem_append_right (by simp [O,Z]; omega)]
        simp [O,Z,two_mul]
  have hs : (sym x).rotate st.val = dk (bb a) ++ .free :: S.drop (2*a+1) := by
    simpa [htake] using (List.take_append_drop (2*a+1) S).symm
  exact ⟨_,hs,good_tail x (by omega) st.val (dk (bb a)) _ (good_dk _ (dyck_bb a)) hs⟩
theorem good_leading (L : List Sym) (h : Good L) :
    (∃ c u, IsDyck u ∧ L = F c ++ dk u) ∨
    (∃ c w T, Dp w ∧ Good T ∧ L = Tail c w T) := by
  obtain ⟨D,Ds,hD,hDs,he⟩ := good_blocks L h
  cases Ds with
  | nil => exact Or.inl ⟨0,D,hD,by simpa [F] using he⟩
  | cons E Es =>
    have he' : L = dk D ++ .free :: (dk E ++ symU Es) := by simpa using he
    have hT := (good_split (dk D) (.free :: (dk E ++ symU Es)) (he' ▸ h)
      (by simpa using hD.1)).2
    have hT' := (good_free_cons _).mp hT
    by_cases hd : D = []
    · subst D
      have he'' : L = .free :: (dk E ++ symU Es) := by simpa using he'
      have hlen : (dk E ++ symU Es).length < L.length := by rw [he'']; simp
      rcases good_leading (dk E ++ symU Es) hT' with ⟨c,u,hu,ht⟩ | ⟨c,w,T,hw,hT,ht⟩
      · exact Or.inl ⟨c+1,u,hu,by rw [he'',ht]; simp [F,List.replicate_succ]⟩
      · exact Or.inr ⟨c+1,w,T,hw,hT,by rw [he'',ht]; simp [Tail,F,List.replicate_succ,List.append_assoc]⟩
    · exact Or.inr ⟨0,D,dk E ++ symU Es,⟨hD,hd⟩,hT',by simpa [Tail,F] using he'⟩
termination_by L.length
theorem good_trailing (L : List Sym) (h : Good L) :
    ∃ T u, Good T ∧ EndsF T ∧ IsDyck u ∧ L = T ++ dk u := by
  obtain ⟨D,Ds,hD,hDs,he⟩ := good_blocks L h
  by_cases hd : Ds = []
  · subst Ds
    exact ⟨[],D,good_nil,Or.inl rfl,hD,by simpa using he⟩
  · obtain ⟨P,hP⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hd)
    let u := Ds.getLast hd
    have hu : IsDyck u := hDs u (List.getLast_mem hd)
    have he' : L = (dk D ++ symU P ++ [.free]) ++ dk u := by
      rw [he,hP]
      simp [u,List.append_assoc]
    refine ⟨_,u,?_,?_,hu,he'⟩
    · exact good_prefix _ _ (he' ▸ h) (by simpa using hu.1)
    · right; simp
theorem mountain_free_count {x : Finset (Fin n)} {r a : ℕ} {T : List Sym}
    (hn : 2*x.card < n) (hs : (sym x).rotate r = dk (bb a) ++ .free :: T) :
    T.count .free + 1 = ell x := by
  have hT := good_tail x hn r (dk (bb a)) T (good_dk _ (dyck_bb a)) hs
  have hgood := good_append _ _ (good_dk _ (dyck_bb a)) ((good_free_cons _).mpr hT)
  have hid := free_length_identity (dk (bb a) ++ .free :: T)
  rw [hgood.tot,add_zero,← hs] at hid
  have hcount := congrArg (List.count Sym.free) hs
  have hr := (List.rotate_perm (sym x) r).count_eq Sym.free
  have hdk : (dk (bb a)).count .free = 0 := List.count_eq_zero.mpr (free_not_mem_dk _)
  simp only [List.count_append,List.count_cons,hdk,beq_self_eq_true,ite_true,Nat.zero_add] at hcount
  simp only [List.length_rotate,sym_length,ones_rotate,ones_sym,hr] at hid
  rw [hr] at hcount
  unfold ell
  omega
theorem F_add (c d : ℕ) : F (c+d) = F c ++ F d := by simp only [F,List.replicate_add]
theorem F_three (c : ℕ) (hc : 2 ≤ c) : .free :: F c = F 3 ++ F (c-2) := by
  rw [← F_add]
  simp only [F,show 3+(c-2)=c+1 by omega,List.replicate_succ]
theorem cover_long_free (p : Fin n) (x : Finset (Fin n)) (r a c j : ℕ) (T : List Sym)
    (hr : r < n) (ha : 1 ≤ a) (hc : 2 ≤ c) (hj : j < a)
    (hs : (sym x).rotate r = dk (bb a) ++ .free :: (F c ++ T))
    (hp : ((r + (if a%2=0 then a else 0) + j : ℕ) : Fin n) = p)
    (hnu : 2 ≤ nuV x) (hav : a = vv x 1)
    (hside : a%2 ≠ 0 → 3 ≤ a ∨ c-2 = ell x-3) : ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i p x := by
  have hs' : (sym x).rotate r = dk (bb a) ++ F 3 ++ (F (c-2) ++ T) := by
    simpa only [← List.cons_append,F_three c hc,List.append_assoc] using hs
  by_cases heven : a%2=0
  · refine ⟨2,by omega,by omega,r,a,F (c-2) ++ T,hr,ha,?_,?_,hnu,hav,heven⟩
    · simpa [dk_bb_pos a ha,List.append_assoc] using hs'
    · exact ⟨a+j,by omega,by omega,by simpa [heven,Nat.add_assoc] using hp⟩
  · refine ⟨4,by omega,by omega,r,a,c-2,T,hr,ha,?_,?_,hnu,hav,by omega,hside heven⟩
    · simpa [dk_bb_pos a ha,List.append_assoc] using hs'
    · exact ⟨j,by omega,hj,by simpa [heven] using hp⟩
theorem present_suffix (x : Finset (Fin n)) (p : Fin n) (r a j : ℕ)
    (u : List Bool) (T : List Sym) (hj : j<a)
    (hs : (sym x).rotate r = dk (bb a) ++ .free :: (T ++ dk u))
    (hp : ((r+j : ℕ) : Fin n) = p) :
    ∃ s, s<n ∧ (sym x).rotate s = dk u ++ dk (bb a) ++ .free :: T ∧
      hits p s u.length (u.length+a) := by
  let A := dk (bb a) ++ .free :: T
  have hs' : (sym x).rotate r = A ++ dk u := by simpa [A,List.append_assoc] using hs
  have hr := rotate_after_prefix x r A (dk u) hs'
  have hl : A.length + u.length = n := by
    simpa [dk_length] using (congrArg List.length hs').symm
  refine ⟨(r+A.length)%n,Nat.mod_lt _ (Nat.pos_of_neZero n),?_,u.length+j,by omega,by omega,?_⟩
  · simpa [A,List.append_assoc] using hr
  · have : ((A.length + u.length : ℕ) : Fin n) = 0 := by rw [hl]; simp
    rw [← hp, Nat.cast_add, fin_cast_mod]
    push_cast at this ⊢
    linear_combination this
theorem two_hills_nu (x : Finset (Fin n)) (r a b c e : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : (sym x).rotate r = dk (bb a) ++ .free :: (F c ++ dk (bb b) ++ F e)) : nuV x = 2 := by
  have h1 := good_dk (bb a) (dyck_bb a)
  have h2 := good_append _ _ h1 good_free
  have h3 := good_append _ _ h2 (good_F c)
  have h4 := good_append _ _ h3 (good_dk (bb b) (dyck_bb b))
  have h5 := good_append _ _ h4 (good_F e)
  have hs' : (sym x).rotate r = dk (bb a) ++ [.free] ++ F c ++ dk (bb b) ++ F e := by
    simpa [List.append_assoc] using hs
  have hQ (s : ℕ) : Q s (MMN.word x) = (a-s)+(b-s) := by
    rw [Q_of_symbols x r _ hs' h5 (by simp)]
    rw [SQ_append _ _ _ h4,SQ_append _ _ _ h3,SQ_append _ _ _ h2,SQ_append _ _ _ h1]
    simp
  simp only [nuV, gap, hQ]
  omega
theorem dk_last_zero (u : List Bool) (hu : Dp u) : (dk u).getLast? = some .zero := by
  obtain ⟨v,hv⟩ := hu.1.shape hu.2
  rw [hv,dk_cons,dk_append]
  exact List.getLast?_concat (l := Sym.one :: dk v)
theorem endsF_terminal (e : ℕ) (u : List Bool) (hu : IsDyck u)
    (he : EndsF (F e ++ dk u)) : u = [] := by
  by_contra hne
  have := dk_last_zero u ⟨hu,hne⟩
  rcases he with he | he <;> simp_all [List.getLast?_append]
theorem cover_five_shape (p : Fin n) (x : Finset (Fin n)) (r a c : ℕ)
    (u w : List Bool) (t : List Sym) (hn : 2*x.card+3  ≤  n)
    (hr : r<n) (hu : IsDyck u) (ha : 1 ≤ a) (hw : Dp w) (ht : Good t) (htf : EndsF t)
    (hs : (sym x).rotate r = dk u ++ dk (bb a) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t)
    (hp : hits p r u.length (u.length+a)) (hav : a=vv x 1) (hodd : a%2=1)
    (hac : a=1 ∨ c ≤ 1) : ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i p x := by
  by_cases hE1 : ¬ (a=1 ∧ c=0 ∧ V23 x ∧ u=bb (vv x 2))
  · by_cases hE2 : ¬ (a=1 ∧ V23 x ∧ w=bb (vv x 2)) ∨ (c=0 ∧ w=[true,false])
    · exact ⟨5,by omega,by omega,r,u,a,c,w,t,hr,hu,ha,
        by simpa [dk_bb_pos a ha,List.append_assoc] using hs,hp,hw,htf,hav,hodd,hac,hE1,hE2⟩
    · have hnot : ¬ (c=0 ∧ w=[true,false]) := by tauto
      obtain ⟨rfl,hv,rfl⟩ : a=1 ∧ V23 x ∧ w=bb (vv x 2) := by tauto
      let b := vv x 2
      have hb : 1 ≤ b := vv2_pos x (by omega) hv
      have hbc : 2 ≤ b ∨ 1 ≤ c := by
        by_contra
        exact hnot ⟨by omega, by change bb b = _; rw [show b = 1 by omega]; rfl⟩
      rcases good_leading t ht with ⟨e,v,hvD,htv⟩ | ⟨e,v,T,hvD,hT,htv⟩
      · have hvnil : v=[] := endsF_terminal e v hvD (htv ▸ htf)
        subst v
        simp only [dk_nil,List.append_nil] at htv
        subst t
        have hune : u≠[] := by
          intro hu0
          have hs' : (sym x).rotate r = dk (bb 1) ++ .free :: (F c ++ dk (bb b) ++ F (e+1)) := by
            have heF : F (e+1) = .free :: F e := by simp only [F,List.replicate_succ]
            simpa only [hu0,dk_nil,List.nil_append,b,List.append_assoc,List.cons_append,
              F_cons_append,heF] using hs
          have := two_hills_nu x r 1 b c (e+1) (by omega) hb hs'
          have := hv.1
          omega
        by_cases h8 : 2 ≤ b ∨ c=1
        · refine ⟨8,by omega,by omega,r,u,c,b,e,hr,⟨hu,hune⟩,hb,?_,hp,hv,rfl,h8⟩
          simpa only [b,show dk (bb 1) = [.one,.zero] by rfl,dk_bb_pos _ hb,
            List.append_assoc,List.cons_append,List.nil_append,List.append_nil,F_cons_append,F_snoc] using hs
        · have hb1 : b=1 := by omega
          refine ⟨9,by omega,by omega,r,u,c-2,e,hr,⟨hu,hune⟩,?_,hp,hv.1,by have := hv.2; change b < _ at this; omega⟩
          have hcF : F c ++ [.free] = F (c-2) ++ F 3 := by
            rw [← F_add]; simp only [F,← List.replicate_succ']; congr 1; omega
          have hs' := hs
          change (sym x).rotate r = dk u ++ dk (bb 1) ++ F c ++ [.free] ++ dk (bb b) ++ [.free] ++ F e at hs'
          rw [hb1] at hs'
          have heF : [.free] ++ F e = F e ++ [.free] := by simpa using (F_snoc e).symm
          have hs'' : (sym x).rotate r = dk u ++ [.one,.zero] ++
              (F c ++ [.free]) ++ [.one,.zero] ++ ([.free] ++ F e) := by
            simpa only [show dk (bb 1) = [.one,.zero] by rfl,List.append_assoc] using hs'
          rw [hcF,heF] at hs''
          simpa only [List.append_assoc] using hs''
      · obtain ⟨j,hj0,hj,hpj⟩ := hp
        have hj : j=u.length := by omega
        subst j
        let s := (r+u.length)%n
        have hs' : (sym x).rotate s = [.one,.zero] ++ F c ++ [.free] ++ O b ++ Z b ++
            F e ++ [.free] ++ dk v ++ [.free] ++ (T ++ dk u) := by
          have hrot := rotate_after_prefix x r (dk u) _
            (by simpa only [List.append_assoc] using hs)
          simpa [s,dk_length,htv,Tail,dk_bb,b,O,Z,List.append_assoc,F_cons_append] using hrot
        refine ⟨7,by omega,by omega,s,c,b,e,v,T++dk u,Nat.mod_lt _ (Nat.pos_of_neZero n),hs',?_,hvD,hv,rfl,hbc⟩
        exact ⟨0,le_rfl,by omega,by simpa [s,Nat.add_zero,fin_cast_mod] using hpj⟩
  · obtain ⟨rfl,rfl,hv,rfl⟩ : a=1 ∧ c=0 ∧ V23 x ∧ u=bb (vv x 2) := by tauto
    have hb : 1 ≤ vv x 2 := vv2_pos x (by omega) hv
    refine ⟨6,by omega,by omega,r,vv x 2,w,t,hr,hb,?_,?_,hw,htf,hv,rfl⟩
    · simpa only [show dk (bb 1) = [.one,.zero] by rfl,dk_bb_pos _ hb,F,List.replicate_zero,
        List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using hs
    · simpa [bb,two_mul] using hp
def chiPat (p : Fin n) (a : ℕ) (z : Finset (Fin n)) : Prop :=
  ∃ st : Fin n, (∀ j < a, st + (j : Fin n) ∈ z) ∧ (∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ z) ∧
    st + ((2 * a : ℕ) : Fin n) ∉ z ∧ st + ((2 * a : ℕ) : Fin n) ∉ fac z ∧
    ∃ j < a, p = st + (((if a % 2 = 0 then a else 0) + j : ℕ) : Fin n)
theorem coverage (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3  ≤  n)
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
theorem rotate_at_hit (x : Finset (Fin n)) (p : Fin n) (r : ℕ) (A B : List Sym)
    (hs : (sym x).rotate r = A ++ B) (hp : hits p r A.length (A.length+1)) :
    (sym x).rotate p.val = B ++ A := by
  obtain ⟨j,hj0,hj,hp⟩ := hp
  have hh := rotate_after_prefix x r A B hs
  have hpv := congrArg Fin.val hp
  simp only [Fin.val_natCast] at hpv
  grind
theorem symbol_at_rotation_head (x : Finset (Fin n)) (p : Fin n) (s : Sym) (T : List Sym)
    (hs : (sym x).rotate p.val = s::T) : symAt x p = s := by
  have hh := symbol_get x p.val _ hs 0 (by simp)
  aesop
theorem domain_one_hill (i : ℕ) (p : Fin n) (x : Finset (Fin n))
    (h : Pat i p x) (hs : symAt x p = .one) :
    ∃ u a B, a%2=1 ∧ Hill x p u a B := by
  obtain ⟨hi,hi9⟩ := pat_index i p x h
  have hsym := pat_symbol i p x h
  interval_cases i
  · simp [hs] at hsym
  · simp [hs] at hsym
  · simp [hs] at hsym
  · obtain ⟨r,a,c,t,h⟩ := h
    exact ⟨[],a,_,h.2.2.2.2.2.2.1,hill4 h⟩
  · obtain ⟨r,u,a,c,w,t,h⟩ := h
    exact ⟨u,a,_,h.2.2.2.2.2.2.2.2.1,hill5 h⟩
  · obtain ⟨r,b,w,t,h⟩ := h
    exact ⟨bb b,1,_,rfl,hill6 h⟩
  · obtain ⟨r,c,b,e,w,t,h⟩ := h
    exact ⟨[],1,_,rfl,hill7 h⟩
  · obtain ⟨r,u,c,b,e,h⟩ := h
    exact ⟨u,1,_,rfl,hill8 h⟩
  · obtain ⟨r,u,c,e,h⟩ := h
    exact ⟨u,1,_,rfl,hill9 h⟩
theorem no_pat_free_free (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (B : List Sym)
    (hs : (sym x).rotate p.val = .free :: .free :: B) : ¬ Pat i p x := by
  intro h
  have hfree := symbol_at_rotation_head x p .free _ hs
  have hsym := pat_symbol i p x h
  have hi : i=1 := by grind
  subst i
  obtain ⟨r,u,hr,hu,hs1,hp⟩ := h
  have hh := rotate_at_hit x p r (dk u) (.free :: .one :: .zero :: F (ell x-1))
    (by simpa [List.append_assoc] using hs1) (by simpa [dk_length] using hp)
  grind
theorem no_pat_one_zero_one (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (B : List Sym)
    (hs : (sym x).rotate p.val = .one :: .zero :: .one :: B) : ¬ Pat i p x := by
  intro h
  obtain ⟨u,a,T,ha,hH⟩ := domain_one_hill i p x h (symbol_at_rotation_head x p .one _ hs)
  obtain ⟨r,j,hj,hr,hp⟩ := hH
  have hh := rotate_marked_hill x p r a j (dk u) T hj hr (by simpa [dk_length] using hp)
  have hz : Z a = .zero :: Z (a-1) := by
    conv_lhs => rw [show a=(a-1)+1 by omega]
    simp [Z,List.replicate_succ]
  have he : O (a-j) ++ .zero :: (Z (a-1) ++ .free :: (T ++ dk u ++ O j)) =
      O 1 ++ .zero :: .one :: B := by
    simpa [hz,O,List.append_assoc] using hh.symm.trans hs
  obtain ⟨_,he⟩ := one_run_unique (a-j) 1 _ _ he
  have hhead := congrArg List.head? he
  cases hd : a-1 with
  | zero => simp [hd,Z] at hhead
  | succ d => simp [hd,Z,List.replicate_succ] at hhead
theorem no_pat_one_zero_zero_free (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (B : List Sym)
    (hs : (sym x).rotate p.val = .one :: .zero :: .zero :: .free :: B) : ¬ Pat i p x := by
  intro h
  obtain ⟨u,a,T,ha,hH⟩ := domain_one_hill i p x h (symbol_at_rotation_head x p .one _ hs)
  obtain ⟨r,j,hj,hr,hp⟩ := hH
  have hh := rotate_marked_hill x p r a j (dk u) T hj hr (by simpa [dk_length] using hp)
  have hz : Z a = .zero :: Z (a-1) := by
    conv_lhs => rw [show a=(a-1)+1 by omega]
    aesop
  have he : O (a-j) ++ .zero :: (Z (a-1) ++ .free :: (T ++ dk u ++ O j)) =
      O 1 ++ .zero :: (Z 1 ++ .free :: B) := by
    simpa only [hz,show O 1 = [Sym.one] by rfl,show Z 1 = [Sym.zero] by rfl,
      List.append_assoc,List.cons_append,List.nil_append] using hh.symm.trans hs
  obtain ⟨_,he⟩ := one_run_unique (a-j) 1 _ _ he
  have he' := (zero_run_unique (a-1) 1 _ _ he).1
  omega
theorem image6_display (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 6 v p x y) : ∃ T, (sym y).rotate p.val = .one :: .zero :: .one :: T := by
  obtain ⟨r,b,w,t,hx,hy⟩ := h
  let A := [.free] ++ O (b-1) ++ Z (b-1) ++ [.free]
  have hA : A.length=2*b := by simp [A,O,Z]; have := hx.2.1; omega
  have hh := rotate_at_hit y p r A (.one :: .zero :: .one :: (dk w ++ .zero :: t))
    (by simpa [A,img6,List.append_assoc] using hy) (by rw [hA]; exact hx.2.2.2.1)
  grind
theorem image7_display (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 7 v p x y) : ∃ T, (sym y).rotate p.val = .free :: .free :: T := by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ := h
  have hh := rotate_at_hit y p r [] (img7 c b e w t) (by simpa using hy) hx.2.2.1
  aesop
theorem image8_display (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 8 v p x y) : ∃ T, (sym y).rotate p.val = .one :: .zero :: .zero :: .free :: T := by
  obtain ⟨r,u,c,b,e,hx,hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.one :: .zero :: .zero :: .free :: (F c ++ O (b-1) ++ Z (b-1) ++ [.free] ++ F e ++ [.one]))
    (by simpa [img8,List.append_assoc,F_cons_append] using hy)
    (by simpa [dk_length] using hx.2.2.2.2.1)
  grind
theorem image9_display (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 9 v p x y) : ∃ T, (sym y).rotate p.val = .free :: .free :: T := by
  obtain ⟨r,u,c,e,hx,hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.free :: .free :: (F c ++ [.one,.zero,.free] ++ [.one,.zero] ++ F e ++ [.free]))
    (by simpa [img9,List.append_assoc] using hy)
    (by simpa [dk_length] using hx.2.2.2.1)
  grind
theorem not_image7_image9 (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2*x.card+3  ≤  n) (h : MMN.Rules.Rel 7 v p x y)
    (h' : MMN.Rules.Rel 9 v' p x' y) : False := by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ := h
  obtain ⟨r',u,c',e',hx',hy'⟩ := h'
  have hh := rotate_at_hit y p r [] (img7 c b e w t) (by simpa using hy) hx.2.2.1
  have hh' := rotate_at_hit y p r' (dk u)
    (.free :: .free :: (F c' ++ [.one,.zero,.free] ++ [.one,.zero] ++ F e' ++ [.free]))
    (by simpa [img9,List.append_assoc] using hy') (by simpa [dk_length] using hx'.2.2.2.1)
  have hs : (sym y).rotate p.val = F (c+3) ++ (dk (bb b) ++ F e ++ .one :: (dk w ++ .zero :: t)) := by
    simp only [img7,List.append_nil,List.append_assoc,List.cons_append,List.nil_append,F_cons_append] at hh
    simpa only [dk_bb,F,List.replicate_succ,List.append_assoc,List.cons_append] using hh
  have hs' : (sym y).rotate p.val = F (c'+2) ++
      (dk (bb 1) ++ .free :: (dk (bb 1) ++ F e' ++ .free :: dk u)) := by
    simpa only [show dk (bb 1) = [.one,.zero] by rfl,F,List.replicate_succ,
      List.append_assoc,List.cons_append,List.nil_append] using hh'
  have hb : 0<b := by rw [hx.2.2.2.2.2.1]; exact vv2_pos x (by omega) hx.2.2.2.2.1
  have head (D : List Bool) (hD : Dp D) (T : List Sym) :
      (dk D ++ T).head? = some .one := by rw [List.head?_append,dk_head_one D hD]; rfl
  obtain ⟨_,hM⟩ := free_run_unique (c+3) (c'+2) _ _
    (by simpa only [List.append_assoc] using head (bb b) (bb_dp b hb) _)
    (head (bb 1) (bb_dp 1 (by omega)) _) (hs.symm.trans hs')
  obtain ⟨_,hT⟩ := mountain_run_unique b 1 _ _ hb (by omega)
    (by simpa only [List.append_assoc] using hM)
  have hT' : F e ++ (.one :: (dk w ++ .zero :: t)) =
      F 1 ++ (.one :: .zero :: .free :: (F e' ++ dk u)) := by
    simpa only [show dk (bb 1) = [.one,.zero] by rfl,show F 1 = [.free] by rfl,
      List.append_assoc,List.cons_append,List.nil_append,F_cons_append] using hT
  obtain ⟨_,hW⟩ := free_run_unique e 1 _ _ rfl rfl hT'
  have hhead := congrArg (fun L : List Sym => L.tail.head?) hW
  have hw := dk_head_one w hx.2.2.2.1
  simp [List.head?_append,hw] at hhead
theorem image_high_disjoint (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2*x.card+3  ≤  n) (hn' : 2*x'.card+3  ≤  n) (hi : 6 ≤ i) (hj : 6 ≤ j)
    (h : MMN.Rules.Rel i v p x y) (h' : MMN.Rules.Rel j v' p x' y) : i=j := by
  have hi9 := (pat_index i p x (rel_pat i v p x y h)).2
  have hj9 := (pat_index j p x' (rel_pat j v' p x' y h')).2
  wlog hij : i<j
  · by_cases he : i=j
    · exact he
    · exact (this j i v' v p x' x y hn' hn hj hi h' h hj9 hi9 (by omega)).symm
  exfalso
  interval_cases i <;> interval_cases j <;> try omega
  all_goals first
    | exact not_image7_image9 v v' p x x' y hn h h'
    | first
      | have e := image6_display v p x y h
      | have e := image7_display v p x y h
      | have e := image8_display v p x y h
      first
      | have e' := image7_display v' p x' y h'
      | have e' := image8_display v' p x' y h'
      | have e' := image9_display v' p x' y h'
      obtain ⟨_,e⟩ := e
      obtain ⟨_,e'⟩ := e'
      simp [e] at e'
theorem nu_two_summands (x : Finset (Fin n)) (w : List Bool) (hw : Dp w)
    (a : ℕ) (ha : 1 ≤ a) (R : List Sym)
    (hQ : ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s (bb a) + SQ s R) :
    2 ≤ nuV x := by
  have := hQ 0; have := hQ 1; have := bq_first_drop w hw; have := SQ_step_le 0 R
  simp only [nuV, gap, bq_bb, Nat.zero_add, Nat.sub_zero] at *
  omega
theorem nu_pat3 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (r a c : ℕ) (w : List Bool) (t : List Sym) (h : pat3 p x r a c w t) : 2 ≤ nuV x :=
  nu_two_summands x w h.2.2.2.2.2.2.2 a h.2.1 t (source3 p x hn r a c w t h).2
theorem nu_pat5_bounds (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym)
    (h : pat5 p x r u a c w t) : 2 ≤ nuV x ∧ (u ≠ [] → 3 ≤ nuV x) := by
  have hs := (source5 p x hn r u a c w t h).2
  obtain ⟨_,hu,ha,_,_,hw,_⟩ := h
  have := hs 0; have := hs 1; have := bq_first_drop w hw; have := SQ_step_le 0 t; have := bq_step_le 0 u
  simp only [nuV, gap, bq_bb, Nat.zero_add, Nat.sub_zero] at *
  exact ⟨by omega, fun h => by have := bq_first_drop u ⟨hu,h⟩; omega⟩
theorem domain_nu (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h : Pat i p x) : 2 ≤ nuV x := by
  obtain ⟨hil,hiu⟩ := pat_index i p x h
  interval_cases i
  · obtain ⟨r,u,h⟩ := h
    have := Q_pat1 p x hn r u h 0; have := Q_pat1 p x hn r u h 1; have := bq_first_drop u h.2.1
    simp only [nuV, gap, Nat.zero_add, ite_true, ite_false, Nat.one_ne_zero] at *
    omega
  · obtain ⟨r,a,t,_,_,_,_,h,_⟩ := h; exact h
  · obtain ⟨r,a,c,w,t,h⟩ := h; exact nu_pat3 p x hn r a c w t h
  · obtain ⟨r,a,c,t,_,_,_,_,h,_⟩ := h; exact h
  · obtain ⟨r,u,a,c,w,t,h⟩ := h; exact (nu_pat5_bounds p x hn r u a c w t h).1
  · obtain ⟨r,b,w,t,_,_,_,_,_,_,hv,_⟩ := h; have := hv.1; omega
  · obtain ⟨r,c,b,e,w,t,_,_,_,_,hv,_⟩ := h; have := hv.1; omega
  · obtain ⟨r,u,c,b,e,_,_,_,_,_,hv,_⟩ := h; have := hv.1; omega
  · obtain ⟨r,u,c,e,_,_,_,_,hv,_⟩ := h; omega
theorem nu_edit_bound (x y : Finset (Fin n)) (A B : ℕ)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ A then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ B then 1 else 0)) : nuV x ≤ nuV y + 1 := by
  have := hQ 0; have := hQ 1
  simp only [nuV, gap, Nat.zero_add, Nat.zero_le, ite_true] at *
  split_ifs at * <;> omega
theorem nu_edit_eq (x y : Finset (Fin n)) (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ A then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ B then 1 else 0)) : nuV y = nuV x := by
  have := hQ 0; have := hQ 1
  simp only [nuV, gap, Nat.zero_add, Nat.zero_le, hA, hB, ite_true] at *
  omega
theorem single_image_rule (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (h : MMN.Rules.Rel i v p x y) (hy1 : nuV y = 1) :
    i = 1 ∨ i = 5 := by
  have hp := rel_pat i v p x y h
  obtain ⟨hil,hiu⟩ := pat_index i p x hp
  have hnx := domain_nu i p x hn hp
  interval_cases i
  · exact .inl rfl
  · obtain ⟨r,a,t,hx,hy⟩ := h
    have hs := Q_mountain_split x y (by omega) r a t v hx.2.1
      (by simpa [dk_bb_pos a hx.2.1, F, List.append_assoc] using hx.2.2.1)
      (by simpa [img2, dk_bb, List.append_assoc] using hy)
    have := hs 0; have := hs 1; have := hx.2.1; have := hx.2.2.2.2.2.2
    simp only [nuV, gap, Nat.zero_add, Nat.zero_le, ite_true] at *
    split_ifs at * <;> omega
  · obtain ⟨r,a,c,w,t,hx,hy⟩ := h
    have hs := Q_rule3 p x y hn r a c w t hx hy
    obtain ⟨_,ha,_,_,_,heven,_,hw⟩ := hx
    have := nu_edit_eq x y (a-1) (hgt w) (by omega) (height_pos w hw) hs
    omega
  · obtain ⟨r,a,c,t,hx,hy⟩ := h
    have hs := Q_mountain_split x y (by omega) r a (F c ++ t) v hx.2.1
      (by simpa [dk_bb_pos a hx.2.1, F, List.append_assoc] using hx.2.2.1)
      (by simpa [img4, dk_bb, List.append_assoc] using hy)
    have := hs 0; have := hs 1
    simp only [nuV, gap, Nat.zero_add, Nat.zero_le, ite_true] at *
    split_ifs at * <;> omega
  · exact .inr rfl
  · obtain ⟨r,b,w,t,hx,hy⟩ := h
    have := nu_edit_bound x y _ _ (Q_rule6 p x y hn r b w t hx hy)
    have := hx.2.2.2.2.2.2.1.1
    omega
  · obtain ⟨r,c,b,e,w,t,hx,hy⟩ := h
    have := nu_edit_bound x y _ _ (Q_rule7 p x y hn r c b e w t hx hy)
    have := hx.2.2.2.2.1.1
    omega
  · obtain ⟨r,u,c,b,e,hx,hy⟩ := h
    have := nu_edit_bound x y _ _ (Q_rule8 p x y hn r u c b e hx hy)
    have := hx.2.2.2.2.2.1.1
    omega
  · have hlen (z : Finset (Fin n)) : (psiX z).length = nuV z := by simp [psiX,psi,Vl,nuV]
    have he := congrArg List.length (part9 p x y hn (h : MMN.Rules.Rel 9 false p x y))
    rw [hlen,hlen] at he
    omega
theorem single_image5 (p : Fin n) (x y : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym)
    (hx : pat5 p x r u a c w t) (hy : (sym y).rotate r = img5 u a c w t)
    (hy1 : nuV y = 1) : a = 1 ∧ u = [] := by
  have hs := Q_rule5 p x y hn r u a c w t hx hy
  have hb := nu_pat5_bounds p x hn r u a c w t hx
  have hh := nu_edit_bound x y _ _ hs
  obtain ⟨_,_,ha,_,_,hw,_⟩ := hx
  have ha1 : a = 1 := by
    by_contra h
    have := nu_edit_eq x y (a-1) (hgt w) (by omega) (height_pos w hw) hs
    omega
  exact ⟨ha1, by by_contra hu; have := hb.2 hu; omega⟩
theorem nu_sBlock (k m : ℕ) (hk : 1 ≤ k) (hn : k < n) :
    nuV (MMN.sBlock n k m) = 1 := by
  have he : MMN.sBlock n k (m % n) = MMN.sBlock n k m := by
    unfold MMN.sBlock
    congr 1
    funext t
    rw [Nat.cast_add, Nat.cast_add, fin_cast_mod]
  have hh := MMN.Top.first_gap_sBlock hk hn (m : Fin n)
  simpa only [Fin.val_natCast, he, nuV, gap] using hh
theorem rotation_start (k m r : ℕ) (A B : List Sym)
    (hs : (sym (MMN.sBlock n k m)).rotate r = A ++ [.free,.one] ++ B) :
    ((r+A.length+1 : ℕ) : Fin n) = (m : Fin n) := by
  have h1 := marked_replicate _ _ r 1 (A ++ [.free]) B .one (by simpa using hs) ⟨A.length+1, by simp, by simp, rfl⟩
  have h2 := marked_replicate _ _ r 1 A (.one :: B) .free (by simpa using hs) ⟨A.length, le_rfl, by omega, rfl⟩
  simp only [symAt_one, symAt_free] at h1 h2
  obtain ⟨_ | t, ht, he⟩ := Finset.mem_image.mp h1
  · push_cast at he ⊢
    linear_combination -he
  refine (h2.1 (Finset.mem_image.mpr ⟨t, by simp at ht ⊢; omega, ?_⟩)).elim
  push_cast at he ⊢
  linear_combination he
theorem good_ones_length (L : List Sym) (h : Good L) : 2 * ones L ≤ L.length := by
  have hh : 2 * (ones L : ℤ) ≤ L.length + sh L := by
    clear h
    induction L with
    | nil => simp
    | cons a L ih => cases a <;> simp [ones_cons, sh_cons] <;> push_cast <;> omega
  rw [h.tot] at hh
  omega
theorem five_free_bound (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (r c : ℕ) (w : List Bool) (t : List Sym) (hx : pat5 p x r [] 1 c w t) : c+2 ≤ ell x := by
  have ht := (source5 p x hn r [] 1 c w t hx).1
  obtain ⟨_,_,_,hs,_,hw,_⟩ := hx
  have hs' : (sym x).rotate r = [.one,.zero] ++ F c ++ [.free] ++ dk w ++ [.free] ++ t := by
    simpa [O,Z,dk] using hs
  have hl := congrArg List.length hs'
  have hc := congrArg ones hs'
  have hwlen := good_ones_length (dk w) (good_dk w hw.1)
  have htlen := good_ones_length t ht
  simp only [List.length_append, List.length_cons, List.length_nil, F, List.length_replicate,
    List.length_rotate, sym_length] at hl
  simp only [ones_rotate, ones_sym, ones_append, ones_cons, ones_F, ones_nil,
    ite_true, show Sym.zero ≠ Sym.one by decide, show Sym.free ≠ Sym.one by decide,
    ite_false, Nat.zero_add, Nat.add_zero] at hc
  unfold ell
  omega
theorem sBlock_range (k m : ℕ) (hk : 1 ≤ k) (hn : 2*k+3 ≤ n) (p : Fin n)
    (h : (∃ i, Pat i p (MMN.sBlock n k m)) ∨
      ∃ i v x, x.card = k ∧ MMN.Rules.Rel i v p x (MMN.sBlock n k m)) :
    ∃ j < n-2*k, ((p.val+2+j : ℕ) : Fin n) = (m : Fin n) := by
  have hs := nu_sBlock (n := n) k m hk (by omega)
  rcases h with ⟨i,hi⟩ | ⟨i,v,x,rfl,hrel⟩
  · have := domain_nu i p _ (by rw [MMN.card_sBlock _ (by omega)]; exact hn) hi
    omega
  rcases single_image_rule i v p x _ (by omega) hrel hs with rfl | rfl
  · obtain ⟨r,u,hx,hy⟩ := hrel
    have he : 3 ≤ ell x := by unfold ell; omega
    have hs := rotation_start _ m r (dk u ++ [.zero,.free,.free] ++ F (ell x - 3)) [] (by
      rw [hy, img1, show ell x - 2 = ell x - 3 + 1 by omega]; simp [F, List.replicate_succ'])
    obtain ⟨j,hj0,hj,rfl⟩ := hx.2.2.2
    refine ⟨ell x-1, by unfold ell; omega, ?_⟩
    rw [← hs, show j = u.length by omega, show ell x - 1 = ell x - 3 + 2 by omega]
    simp [dk, F]
    ring
  · obtain ⟨r,u,a,c,w,t,hx,hy⟩ := hrel
    obtain ⟨rfl,rfl⟩ := single_image5 p x _ (by omega) r u a c w t hx hy hs
    have hc := five_free_bound p x (by omega) r c w t hx
    have hs := rotation_start _ m r ([.free] ++ F c) (dk w ++ [.zero] ++ t) (by
      rw [hy]; simp [img5, dk, O, Z, F_cons_append])
    obtain ⟨j,hj0,hj,rfl⟩ := hx.2.2.2.2.1
    refine ⟨c, by unfold ell at hc; omega, ?_⟩
    rw [← hs, show j = 0 by simp at hj; omega]
    simp [F, fin_cast_mod]
    ring
theorem rep_run_unique (s t : Sym) (hts : t ≠ s) (a b : ℕ) (X Y : List Sym)
    (h : List.replicate a s ++ t :: X = List.replicate b s ++ t :: Y) : a = b ∧ X = Y := by
  induction a generalizing b <;> cases b <;> simp_all [List.replicate_succ, eq_comm]
theorem zero_tail_unique (j j' : ℕ) (X Y : List Sym)
    (h : X ++ .one :: Z j = Y ++ .one :: Z j') : j = j' :=
  (rep_run_unique .zero .one (by decide) j j' _ _
    (by simpa [Z, List.append_assoc] using congrArg List.reverse h)).1
theorem O_snoc (a : ℕ) (ha : 1 ≤ a) : O a = O (a - 1) ++ [.one] := by
  conv_lhs => rw [show a = (a - 1) + 1 by omega]
  simp [O, List.replicate_succ']
theorem dk_replicate_true (m : ℕ) : dk (List.replicate m true) = O m := by simp [dk, O]
theorem dk_replicate_false (m : ℕ) : dk (List.replicate m false) = Z m := by simp [dk, Z]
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
theorem all_free_of_eq (A B T : List Sym) (m : ℕ) (hT : Sym.free ∉ T)
    (h : A ++ .free :: B = F m ++ T) : A = F A.length := by
  rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · apply List.eq_replicate_iff.mpr
    refine ⟨rfl, fun b hb => ?_⟩
    have : b ∈ F m := by rw [h1]; simp [hb]
    exact List.eq_of_mem_replicate this
  · exact absurd (by rw [h2]; simp : Sym.free ∈ T) hT
theorem ht_all_true (E : List Bool) (h : ∀ b ∈ E, b = true) : ht E = E.length := by
  induction E with
  | nil => simp
  | cons b E ih => simp_all [ht_cons]; ring
theorem ht_all_false (E : List Bool) (h : ∀ b ∈ E, b = false) : ht E = -(E.length : ℤ) := by
  induction E with
  | nil => simp
  | cons b E ih => simp_all [ht_cons]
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
theorem dyck_zero_unique (w w' : List Bool) (hw : IsDyck w) (hw' : IsDyck w')
    (X Y : List Sym) (h : dk w ++ .zero :: X = dk w' ++ .zero :: Y) : w = w' ∧ X = Y :=
  hill_prefix_unique w w' X Y hw hw' (congrArg (Sym.one :: ·) h)
theorem bb_dyck_suffix (E u : List Bool) (m : ℕ) (hu : IsDyck u) (h : E ++ u = bb m) :
    u = [] ∨ u = bb m := by
  rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · have hE : ∀ b ∈ E, b = true := fun b hb =>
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
theorem good_of_free_rot (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ) (L : List Sym)
    (h : (sym x).rotate r = .free :: L) : Good (.free :: L) := by
  obtain ⟨Ds, -, hD, he⟩ := sym_cut_exists_nat x hx r L h
  rw [he]; exact good_symU Ds hD
theorem nu_single (x : Finset (Fin n)) (hx : 2 * x.card < n) (r a m : ℕ) (ha : 1 ≤ a)
    (hs : (sym x).rotate r = .free :: (F m ++ dk (bb a))) : nuV x = 1 := by
  have hQ (s : ℕ) : Q s (MMN.word x) = a - s := by
    rw [Q_of_symbols x r _ hs (good_of_free_rot x hx r _ hs) (by simp), SQ_free_cons,
      SQ_append _ _ _ (good_F m), SQ_F, SQ_dk, bq_bb]
    simp
  simp only [nuV, gap, hQ]
  omega
theorem v1_le_block (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ) (w : List Bool)
    (hw : Dp w) (R : List Sym) (hs : (sym x).rotate r = .free :: (dk w ++ R)) :
    vv x 1 ≤ hgt w := by
  have hg := good_of_free_rot x hx r _ hs
  have hg' : Good (dk w ++ R) := (good_free_cons _).mp hg
  have hR : Good R := (good_split (dk w) R hg' (by rw [sh_dk]; exact hw.1.1)).2
  apply height_at_least_min x hx w hw R hR
  intro s
  rw [Q_of_symbols x r _ hs hg (by simp), SQ_free_cons, SQ_append _ _ _ (good_dk w hw.1), SQ_dk]
theorem v1_free10 (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ) (R : List Sym)
    (hs : (sym x).rotate r = .free :: .one :: .zero :: R) : vv x 1 ≤ 1 := by
  simpa using v1_le_block x hx r (bb 1) (bb_dp 1 (by omega)) R (by simpa [bb, dk] using hs)
theorem asc_count (x : Finset (Fin n)) (hx : 2 * x.card < n) (s : ℕ) :
    (asc (Vl (MMN.word x))).countP (fun v => decide (s < v)) = gap (MMN.word x) s := by
  have hc := List.Perm.countP_eq (fun v => decide (s < v))
    (List.mergeSort_perm (Vl (MMN.word x)) (fun a b => decide (a ≤ b)))
  change (asc (Vl (MMN.word x))).countP _ = _ at hc
  rw [hc]
  exact Vl_count_gt _ (gap_antitone x hx) s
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
theorem rot_at (x : Finset (Fin n)) (p : Fin n) (r : ℕ) (A B : List Sym)
    (hs : (sym x).rotate r = A ++ B) (hp : ((r + A.length : ℕ) : Fin n) = p) :
    (sym x).rotate p.val = B ++ A := by
  have hh := rotate_after_prefix x r A B hs
  have hpv := congrArg Fin.val hp
  simp only [Fin.val_natCast] at hpv
  rwa [hpv] at hh
theorem Z_split (a j : ℕ) (hj : j ≤ a) : Z a = Z j ++ Z (a - j) := by
  simp only [Z, ← List.replicate_add]; congr 1; omega
theorem hill_syms (a : ℕ) (ha : 1 ≤ a) :
    [Sym.one] ++ O (a - 1) ++ Z (a - 1) ++ [Sym.zero] = O a ++ Z a := by
  rw [← dk_bb, dk_bb_pos a ha]
theorem F_pred (m : ℕ) (hm : 1 ≤ m) : F m = .free :: F (m - 1) := by
  conv_lhs => rw [show m = (m - 1) + 1 by omega]
  simp [F, List.replicate_succ]
theorem disp1 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (h : MMN.Rules.Rel 1 v p x y) :
    ∃ u, Dp u ∧ (sym y).rotate p.val = .zero :: (F (ell x) ++ .one :: dk u) := by
  obtain ⟨r, u, ⟨hr, hu, hs, hp⟩, hy⟩ := h
  have hh := rotate_at_hit y p r (dk u) (.zero :: .free :: .free :: (F (ell x - 2) ++ [.one]))
    (by simpa [img1, List.append_assoc] using hy) (by simpa [dk_length] using hp)
  have hl : 3 ≤ ell x := by unfold ell; omega
  have hF : F (ell x) = .free :: .free :: F (ell x - 2) := by
    conv_lhs => rw [show ell x = (ell x - 2) + 1 + 1 by omega]
    simp [F, List.replicate_succ]
  refine ⟨u, hu, ?_⟩
  rw [hh, hF]; simp [List.append_assoc]
theorem disp_even (y : Finset (Fin n)) (p : Fin n) (r a : ℕ) (R : List Sym) (ha : 1 ≤ a)
    (hy : (sym y).rotate r = [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ R)
    (hp : hits p r a (2 * a)) :
    (∃ m j, 1 ≤ m ∧ m + j = a - 1 ∧
        (sym y).rotate p.val = Z m ++ .free :: (R ++ .free :: (O (a - 1) ++ Z j))) ∨
      (sym y).rotate p.val = .free :: (R ++ .free :: (O (a - 1) ++ Z (a - 1))) := by
  obtain ⟨j, hj0, hj1, hp⟩ := hp
  by_cases hj : j + 1 < 2 * a
  · left
    refine ⟨a - 1 - (j - a), j - a, by omega, by omega, ?_⟩
    have hh := rot_at y p r ([.free] ++ O (a - 1) ++ Z (j - a))
      (Z (a - 1 - (j - a)) ++ .free :: R)
      (by rw [hy, Z_split (a - 1) (j - a) (by omega)]; simp [List.append_assoc])
      (by convert hp using 3; simp [O, Z]; omega)
    rw [hh]; simp [List.append_assoc]
  · right
    have hh := rot_at y p r ([.free] ++ O (a - 1) ++ Z (a - 1)) (.free :: R)
      (by rw [hy]; simp [List.append_assoc])
      (by convert hp using 3; simp [O, Z]; omega)
    rw [hh]; simp [List.append_assoc]
theorem disp2 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 2 v p x y) :
    ∃ r a t, pat2 p x r a t ∧
      ((∃ m j, 1 ≤ m ∧ m + j = a - 1 ∧
        (sym y).rotate p.val = Z m ++ .free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z j))) ∨
       (sym y).rotate p.val = .free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z (a - 1)))) := by
  obtain ⟨r, a, t, hx, hy⟩ := h
  exact ⟨r, a, t, hx, disp_even y p r a (var3 v ++ t) hx.2.1
    (by rw [hy]; simp [img2, List.append_assoc]) hx.2.2.2.1⟩
theorem disp3 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 3 v p x y) :
    ∃ r a c w t, pat3 p x r a c w t ∧ (sym y).rotate r = img3 a c w t ∧
      ((∃ m j, 1 ≤ m ∧ m + j = a - 1 ∧
        (sym y).rotate p.val = Z m ++ .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ .free :: (O (a - 1) ++ Z j))) ∨
       (sym y).rotate p.val = .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ .free :: (O (a - 1) ++ Z (a - 1)))) := by
  obtain ⟨r, a, c, w, t, hx, hy⟩ := h
  exact ⟨r, a, c, w, t, hx, hy, disp_even y p r a _ hx.2.1
    (by rw [hy]; simp [img3, List.append_assoc]) hx.2.2.2.1⟩
theorem disp_odd (y : Finset (Fin n)) (p : Fin n) (r a : ℕ) (U R : List Sym) (ha : 1 ≤ a)
    (hy : (sym y).rotate r = U ++ [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ R)
    (hp : hits p r U.length (U.length + a)) :
    (sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free :: (R ++ U)) ∨
      ∃ j, j < a - 1 ∧ (sym y).rotate r = (U ++ [.free]) ++ dk (bb (a - 1)) ++ .free :: R ∧
        ((r + (U ++ [Sym.free]).length + j : ℕ) : Fin n) = p := by
  obtain ⟨j, hj0, hj1, hp⟩ := hp
  by_cases hj : j = U.length
  · left
    subst hj
    have hh := rot_at y p r U (.free :: (O (a - 1) ++ Z (a - 1) ++ .free :: R))
      (by rw [hy]; simp [List.append_assoc]) hp
    rw [hh]; simp [List.append_assoc]
  · right
    refine ⟨j - U.length - 1, by omega, by rw [hy, dk_bb]; simp [List.append_assoc], ?_⟩
    convert hp using 2; simp; omega
theorem disp4 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 4 v p x y) :
    ∃ r a c t, pat4 p x r a c t ∧
      ((sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free :: (var3 v ++ F c ++ t)) ∨
      ∃ j, j < a - 1 ∧ (sym y).rotate r = [.free] ++ dk (bb (a - 1)) ++ .free :: (var3 v ++ F c ++ t) ∧
        ((r + [Sym.free].length + j : ℕ) : Fin n) = p) := by
  obtain ⟨r, a, c, t, hx, hy⟩ := h
  refine ⟨r, a, c, t, hx, ?_⟩
  have hd := disp_odd y p r a [] (var3 v ++ F c ++ t) hx.2.1
    (by rw [hy]; simp [img4, List.append_assoc]) (by simpa using hx.2.2.2.1)
  simpa [List.append_assoc] using hd
theorem disp5 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 5 v p x y) :
    ∃ r u a c w t, pat5 p x r u a c w t ∧ (sym y).rotate r = img5 u a c w t ∧
      ((sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ dk u)) ∨
      ∃ j, j < a - 1 ∧ (sym y).rotate r = (dk u ++ [.free]) ++ dk (bb (a - 1)) ++ .free ::
          (F c ++ .one :: (dk w ++ .zero :: t)) ∧
        ((r + (dk u ++ [Sym.free]).length + j : ℕ) : Fin n) = p) := by
  obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
  exact ⟨r, u, a, c, w, t, hx, hy, disp_odd y p r a (dk u) _ hx.2.2.1
    (by rw [hy]; simp [img5, List.append_assoc]) (by simpa [dk_length] using hx.2.2.2.2.1)⟩
theorem pat1_disp {p : Fin n} {y : Finset (Fin n)} (h : Pat 1 p y) :
    ∃ u, Dp u ∧ (sym y).rotate p.val = .free :: .one :: .zero :: (F (ell y - 1) ++ dk u) := by
  obtain ⟨r, u, hr, hu, hs, hp⟩ := h
  have hh := rotate_at_hit y p r (dk u) (.free :: .one :: .zero :: F (ell y - 1))
    (by simpa [List.append_assoc] using hs) (by simpa [dk_length] using hp)
  exact ⟨u, hu, by rw [hh]; simp⟩
theorem pat23_disp {p : Fin n} {y : Finset (Fin n)} (hn : 2 * y.card + 3 ≤ n)
    (h : Pat 2 p y ∨ Pat 3 p y) :
    ∃ a j P, 1 ≤ a ∧ j < a ∧ a % 2 = 0 ∧ 2 ≤ nuV y ∧
      (sym y).rotate p.val = Z (a - j) ++ .free :: (P ++ O a ++ Z j) := by
  rcases h with h | h
  · have hnu := domain_nu 2 p y hn h
    obtain ⟨r, a, t, hr, ha, hs, ⟨j, hj0, hj1, hp⟩, _, _, heven⟩ := h
    refine ⟨a, j - a, F 2 ++ t, ha, by omega, heven, hnu, ?_⟩
    have hh := rot_at y p r (O a ++ Z (j - a)) (Z (a - (j - a)) ++ F 3 ++ t)
      (by rw [← List.append_assoc, ← List.append_assoc, List.append_assoc (O a),
            ← Z_split a (j - a) (by omega), ← hill_syms a ha]
          simpa [List.append_assoc] using hs)
      (by convert hp using 3; simp [O, Z]; omega)
    rw [hh]; simp [F, List.append_assoc, List.replicate_succ]
  · have hnu := domain_nu 3 p y hn h
    obtain ⟨r, a, c, w, t, hr, ha, hs, ⟨j, hj0, hj1, hp⟩, _, heven, _, _⟩ := h
    refine ⟨a, j - a, F c ++ dk w ++ .free :: t, ha, by omega, heven, hnu, ?_⟩
    have hh := rot_at y p r (O a ++ Z (j - a))
      (Z (a - (j - a)) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t)
      (by rw [show O a ++ Z (j - a) ++ (Z (a - (j - a)) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t)
            = O a ++ (Z (j - a) ++ Z (a - (j - a))) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t by
              simp [List.append_assoc],
            ← Z_split a (j - a) (by omega), ← hill_syms a ha]
          simpa [List.append_assoc] using hs)
      (by convert hp using 3; simp [O, Z]; omega)
    rw [hh]; simp [List.append_assoc, F_cons_append]
theorem pat_of_zero (j : ℕ) (p : Fin n) (y : Finset (Fin n)) (hj : Pat j p y)
    (hs : symAt y p = .zero) : Pat 2 p y ∨ Pat 3 p y := by
  have := pat_symbol j p y hj
  obtain ⟨h1, h9⟩ := pat_index j p y hj
  interval_cases j <;> simp_all
theorem pat_of_free (j : ℕ) (p : Fin n) (y : Finset (Fin n)) (hj : Pat j p y)
    (hs : symAt y p = .free) : Pat 1 p y := by
  have := pat_symbol j p y hj
  obtain ⟨h1, h9⟩ := pat_index j p y hj
  interval_cases j <;> simp_all
theorem Z_head (m : ℕ) (hm : 1 ≤ m) (L : List Sym) : ∃ T, Z m ++ L = .zero :: T := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ⟨_, rfl⟩
theorem Z_sym {y : Finset (Fin n)} {p : Fin n} {m : ℕ} {L : List Sym}
    (h : (sym y).rotate p.val = Z m ++ L) (hm : 1 ≤ m) : symAt y p = .zero :=
  symbol_at_rotation_head y p _ _ (h.trans (Z_head m hm L).choose_spec)
theorem O_head (m : ℕ) (hm : 1 ≤ m) (L : List Sym) : ∃ T, O m ++ L = .one :: T := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ⟨_, rfl⟩
theorem dk_cons_one (w : List Bool) (hw : Dp w) : ∃ T, dk w = .one :: T :=
  ⟨(dk w).tail, by have := dk_head_one w hw; cases h : dk w <;> simp_all⟩
theorem pat2_flat {p : Fin n} {x : Finset (Fin n)} {r a : ℕ} (hx : 2 * x.card < n)
    (h : pat2 p x r a (F k)) : False := by
  obtain ⟨hr, ha, hs, hp, hnu, hav, heven⟩ := h
  have hsx : (sym x).rotate r = dk (bb a) ++ (F 3 ++ F k) := by
    rw [hs, dk_bb_pos a ha]; simp [List.append_assoc]
  have := nu_single x hx _ a (2 + k) ha
    (by rw [rotate_after_prefix x r _ _ hsx]; simp only [F, ← List.replicate_add]
        rw [show 3 + k = (2 + k) + 1 by omega, List.replicate_succ]; rfl)
  omega
theorem zero_hill_contra (y : Finset (Fin n)) (p : Fin n) (hny : 2 * y.card + 3 ≤ n)
    (m j a : ℕ) (R : List Sym) (ha : 2 ≤ a) (heven : a % 2 = 0)
    (hd : (sym y).rotate p.val = Z m ++ .free :: (R ++ .free :: (O (a - 1) ++ Z j)))
    (hmj : m + j = a - 1) (hpat : Pat 2 p y ∨ Pat 3 p y) : False := by
  obtain ⟨a', jj, P, ha', hjj, heven', -, hd'⟩ := pat23_disp hny hpat
  obtain ⟨hm, et⟩ := zero_run_unique m (a' - jj) _ _ (hd.symm.trans hd')
  have e2 : (R ++ .free :: O (a - 1 - 1)) ++ .one :: Z j = (P ++ O (a' - 1)) ++ .one :: Z jj := by
    rw [O_snoc (a - 1) (by omega), O_snoc a' ha'] at et
    simpa [List.append_assoc] using et
  have := zero_tail_unique j jj _ _ e2
  omega
theorem odd_free_contra (y : Finset (Fin n)) (p : Fin n) (a : ℕ) (ha : 1 ≤ a) (hodd : a % 2 = 1)
    (R : List Sym) (hd : (sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free :: R))
    (h1 : Pat 1 p y) : False := by
  by_cases ha1 : a = 1
  · subst ha1
    exact no_pat_free_free 1 p y R (by simpa [O, Z] using hd) h1
  · obtain ⟨u, -, hd'⟩ := pat1_disp h1
    obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 2 := ⟨a - 3, by omega⟩
    rw [hk] at hd
    have e := hd.symm.trans hd'
    simp [O, List.replicate_succ] at e
theorem odd_one_contra (y : Finset (Fin n)) (p : Fin n) (r a j : ℕ) (U R : List Sym)
    (hodd : a % 2 = 1) (hj : j < a - 1)
    (hs : (sym y).rotate r = U ++ dk (bb (a - 1)) ++ .free :: R)
    (hp : ((r + U.length + j : ℕ) : Fin n) = p) (i : ℕ) (hi : Pat i p y) : False := by
  have hh := rotate_marked_hill y p r (a - 1) j U R hj hs hp
  obtain ⟨T, hT⟩ := O_head (a - 1 - j) (by omega) (Z (a - 1) ++ .free :: (R ++ U ++ O j))
  have hone := symbol_at_rotation_head y p .one T (by rw [hh, List.append_assoc, hT])
  obtain ⟨u', a', B', hodd', r', j', hj', hs', hp'⟩ := domain_one_hill i p y hi hone
  obtain ⟨he, -, -⟩ := marked_hill_unique y p r r' (a - 1) a' j j' U (dk u') R B' hj hj' hs hs' hp
    (by simpa [dk_length] using hp')
  omega
theorem low_not_dom (i j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi : i ≤ 5) (h : MMN.Rules.Rel i v p x y) : ¬ Pat j p y := by
  intro hj
  have hny : 2 * y.card + 3 ≤ n := by rw [rule_card i v p x y hn h]; exact hn
  have hy : 2 * y.card < n := by omega
  have hx : 2 * x.card < n := by omega
  obtain ⟨hi1, -⟩ := pat_index i p x (rel_pat i v p x y h)
  interval_cases i
  · obtain ⟨u, hu, hd⟩ := disp1 hn h
    have hz := pat_of_zero j p y hj (symbol_at_rotation_head y p _ _ hd)
    obtain ⟨a, jj, P, ha, hjj, -, hnu, hd'⟩ := pat23_disp hny hz
    have hl : 3 ≤ ell x := by unfold ell; omega
    have e : Z 1 ++ .free :: (F (ell x - 1) ++ .one :: dk u) =
        Z (a - jj) ++ .free :: (P ++ O a ++ Z jj) := by
      rw [← hd', hd, F_pred (ell x) (by omega)]; rfl
    obtain ⟨h1, et⟩ := zero_run_unique 1 (a - jj) _ _ e
    obtain ⟨c, d, hcd, hdd⟩ := free_dk_split P (O a ++ Z jj) (ell x - 1) (true :: u)
      (by obtain ⟨T, hT⟩ := O_head a ha (Z jj); rw [hT]; rfl)
      (by rw [← List.append_assoc, ← et]; rfl)
    have hd2 : d = List.replicate a true ++ List.replicate (a - 1) false := by
      apply dk_injective
      rw [hdd, dk_append, dk_replicate_true, dk_replicate_false, show jj = a - 1 by omega]
    rw [hd2] at hcd
    have hub := dyck_hill_tail u c hu.1 a ha hcd
    have hrot := rotate_after_prefix y p.val [.zero] (F (ell x) ++ .one :: dk u)
      (by rw [hd]; rfl)
    have h1 := nu_single y hy _ a (ell x - 1) ha
      (by rw [hrot, hub, F_pred (ell x) (by omega), dk_bb_pos a ha, dk_bb]
          simp [List.append_assoc])
    omega
  · obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hd⟩ | hD⟩ := disp2 h
    · exact zero_hill_contra y p hny m jj a _ (by omega) hx2.2.2.2.2.2.2 hd hmj
        (pat_of_zero j p y hj (Z_sym hd hm))
    · have h1 := pat_of_free j p y hj (symbol_at_rotation_head y p .free _ hD)
      cases v
      · obtain ⟨u', hu', hd'⟩ := pat1_disp h1
        have ht := all_free_of_eq (Sym.free :: t) _ (dk u') (ell y - 1) (free_not_mem_dk u')
          (by simpa [var3, List.append_assoc] using hD.symm.trans hd')
        simp only [F, List.length_cons, List.replicate_succ, List.cons.injEq, true_and] at ht
        exact pat2_flat hx (ht ▸ hx2)
      · exact no_pat_free_free 1 p y (.one :: .zero :: (t ++ .free :: (O (a - 1) ++ Z (a - 1))))
          (by rw [hD]; simp [var3]) h1
  · obtain ⟨r, a, c, w, t, ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩, -, ⟨m, jj, hm, hmj, hd⟩ | hD⟩ := disp3 h
    · exact zero_hill_contra y p hny m jj a _ (by omega) heven hd hmj (pat_of_zero j p y hj (Z_sym hd hm))
    · have h1 := pat_of_free j p y hj (symbol_at_rotation_head y p .free _ hD)
      by_cases hc0 : c = 0
      · subst hc0
        obtain ⟨u', -, hd'⟩ := pat1_disp h1
        obtain ⟨T, hT⟩ := dk_cons_one w hw
        have e := hD.symm.trans hd'
        rw [hT] at e
        simp [F] at e
      · exact no_pat_free_free 1 p y _ (by rw [hD, F_pred c (by omega)]; rfl) h1
  · obtain ⟨r, a, c, t, ⟨hr, ha, -, -, -, -, hodd, -⟩, hA | ⟨jj, hjj, hs, hp⟩⟩ := disp4 h
    · exact odd_free_contra y p a ha hodd _ hA
        (pat_of_free j p y hj (symbol_at_rotation_head y p .free _ hA))
    · exact odd_one_contra y p r a jj _ _ hodd hjj hs hp j hj
  · obtain ⟨r, u, a, c, w, t, ⟨hr, hu, ha, -, -, -, -, -, hodd, -⟩, -, hA | ⟨jj, hjj, hs, hp⟩⟩ := disp5 h
    · exact odd_free_contra y p a ha hodd _ hA
        (pat_of_free j p y hj (symbol_at_rotation_head y p .free _ hA))
    · exact odd_one_contra y p r a jj _ _ hodd hjj hs hp j hj
theorem head_ne {y : Finset (Fin n)} {p : Fin n} {s s' : Sym} {T T' : List Sym}
    (h1 : (sym y).rotate p.val = s :: T) (h2 : (sym y).rotate p.val = s' :: T')
    (hne : s ≠ s') : False :=
  hne (List.cons.inj (h1.symm.trans h2)).1
theorem free_ne_marked {y : Finset (Fin n)} {p : Fin n} {r a j : ℕ}
    {U B T : List Sym} (hf : (sym y).rotate p.val = .free :: T) (hj : j < a)
    (hs : (sym y).rotate r = U ++ dk (bb a) ++ .free :: B)
    (hp : ((r + U.length + j : ℕ) : Fin n) = p) : False := by
  have hh := rotate_marked_hill y p r a j U B hj hs hp
  obtain ⟨T', hT⟩ := O_head (a-j) (by omega) (Z a ++ .free :: (B ++ U ++ O j))
  exact head_ne hf (hh.trans (by rw [List.append_assoc, hT])) (by decide)
theorem F3_split (m : ℕ) (hm : 3 ≤ m) : F m = .free :: .free :: .free :: F (m - 3) := by
  conv_lhs => rw [show m = (m - 3) + 1 + 1 + 1 by omega]
  simp [F, List.replicate_succ]
theorem x_free10 (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ) (A T : List Sym)
    (hs : (sym x).rotate r = A ++ .free :: .one :: .zero :: T) : vv x 1 ≤ 1 := by
  have hh := rotate_after_prefix x r A _ hs
  exact v1_free10 x hx _ (T ++ A) (by rw [hh]; simp)
theorem disp7 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 7 v p x y) :
    ∃ r c b e w t, pat7 p x r c b e w t ∧ (sym y).rotate r = img7 c b e w t ∧ (sym y).rotate p.val =
      .free :: .free :: (F c ++ .free :: (O b ++ Z b ++ F e ++ .one :: (dk w ++ .zero :: t))) := by
  obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
  have hh := rotate_at_hit y p r [] (img7 c b e w t) (by simpa using hy) hx.2.2.1
  exact ⟨r, c, b, e, w, t, hx, hy, by rw [hh]; simp [img7, List.append_assoc]⟩
theorem disp8 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 8 v p x y) :
    ∃ u T, Dp u ∧ (sym y).rotate p.val = .one :: .zero :: .zero :: .free :: (T ++ dk u) := by
  obtain ⟨r, u, c, b, e, hx, hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.one :: .zero :: .zero :: .free :: (F c ++ O (b - 1) ++ Z (b - 1) ++ [.free] ++ F e ++ [.one]))
    (by simpa [img8, List.append_assoc, F_cons_append] using hy)
    (by simpa [dk_length] using hx.2.2.2.2.1)
  exact ⟨u, F c ++ O (b - 1) ++ Z (b - 1) ++ [.free] ++ F e ++ [.one], hx.2.1, by rw [hh]; rfl⟩
theorem disp9 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 9 v p x y) :
    ∃ u c e, Dp u ∧ (sym y).rotate p.val = .free :: .free ::
      (F c ++ .one :: .zero :: .free :: .one :: .zero :: (F e ++ .free :: dk u)) := by
  obtain ⟨r, u, c, e, hx, hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.free :: .free :: (F c ++ [.one, .zero, .free] ++ [.one, .zero] ++ F e ++ [.free]))
    (by simpa [img9, List.append_assoc] using hy)
    (by simpa [dk_length] using hx.2.2.2.1)
  exact ⟨u, c, e, hx.2.1, by rw [hh]; simp [List.append_assoc]⟩
theorem img_sym (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (h : MMN.Rules.Rel i v p x y) :
    (symAt y p = .zero → i ≤ 3) ∧ (symAt y p = .one → 4 ≤ i ∧ i ≠ 7 ∧ i ≠ 9) ∧
      (symAt y p = .free → 2 ≤ i ∧ i ≠ 6 ∧ i ≠ 8) := by
  obtain ⟨hi1, hi9⟩ := pat_index i p x (rel_pat i v p x y h)
  interval_cases i
  · obtain ⟨u, hu, hd⟩ := disp1 hn h
    rw [symbol_at_rotation_head y p _ _ hd]; simp
  · obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hd⟩ | hd⟩ := disp2 h
    · rw [Z_sym hd hm]; simp
    · rw [symbol_at_rotation_head y p _ _ hd]; simp
  · obtain ⟨r, a, c, w, t, hx3, -, ⟨m, jj, hm, hmj, hd⟩ | hd⟩ := disp3 h
    · rw [Z_sym hd hm]; simp
    · rw [symbol_at_rotation_head y p _ _ hd]; simp
  · obtain ⟨r, a, c, t, hx4, hd | ⟨jj, hjj, hs, hp⟩⟩ := disp4 h
    · rw [symbol_at_rotation_head y p _ _ hd]; simp
    · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs hp
      obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
        (Z (a - 1) ++ .free :: ((var3 v ++ F c ++ t) ++ [.free] ++ O jj))
      rw [symbol_at_rotation_head y p .one T (by rw [hh, List.append_assoc, hT])]; simp
  · obtain ⟨r, u, a, c, w, t, hx5, -, hd | ⟨jj, hjj, hs, hp⟩⟩ := disp5 h
    · rw [symbol_at_rotation_head y p _ _ hd]; simp
    · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs hp
      obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
        (Z (a - 1) ++ .free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ (dk u ++ [.free]) ++ O jj))
      rw [symbol_at_rotation_head y p .one T (by rw [hh, List.append_assoc, hT])]; simp
  · obtain ⟨T, hT⟩ := image6_display v p x y h
    rw [symbol_at_rotation_head y p _ _ hT]; simp
  · obtain ⟨T, hT⟩ := image7_display v p x y h
    rw [symbol_at_rotation_head y p _ _ hT]; simp
  · obtain ⟨T, hT⟩ := image8_display v p x y h
    rw [symbol_at_rotation_head y p _ _ hT]; simp
  · obtain ⟨T, hT⟩ := image9_display v p x y h
    rw [symbol_at_rotation_head y p _ _ hT]; simp
theorem zero_ne_image {i m : ℕ} {v : Bool} {p : Fin n} {x y : Finset (Fin n)}
    {T : List Sym} (hi : 3 < i) (hn : 2 * x.card + 3 ≤ n)
    (h : MMN.Rules.Rel i v p x y) (hm : 1 ≤ m)
    (hz : (sym y).rotate p.val = Z m ++ T) : False := by
  have := (img_sym i v p x y hn h).1 (Z_sym hz hm)
  omega
theorem img_compat (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel i v p x y) (h' : MMN.Rules.Rel j v' p x' y) :
    (i ≤ 3 ∧ j ≤ 3) ∨ (4 ≤ i ∧ i ≠ 7 ∧ i ≠ 9 ∧ 4 ≤ j ∧ j ≠ 7 ∧ j ≠ 9) ∨
      (2 ≤ i ∧ i ≠ 6 ∧ i ≠ 8 ∧ 2 ≤ j ∧ j ≠ 6 ∧ j ≠ 8) := by
  have A := img_sym i v p x y hn h
  have B := img_sym j v' p x' y hn' h'
  cases hs : symAt y p
  · have a := A.2.1 hs; have b := B.2.1 hs; omega
  · have a := A.1 hs; have b := B.1 hs; omega
  · have a := A.2.2 hs; have b := B.2.2 hs; omega
theorem var3_vs_three (v : Bool) (c : ℕ) (hc : c ≤ 1) (w : List Bool) (hw : Dp w) (X Y : List Sym)
    (h : var3 v ++ X = F c ++ .one :: (dk w ++ Y)) : False := by
  obtain ⟨T, hT⟩ := dk_cons_one w hw
  rw [hT] at h
  interval_cases c <;> cases v <;> simp [var3, F] at h
theorem even_free_vs_odd (v : Bool) (a' : ℕ) (ha' : 1 ≤ a') (hodd : a' % 2 = 1) (ha1 : a' ≠ 1)
    (X R : List Sym) (h : var3 v ++ X = O (a' - 1) ++ Z (a' - 1) ++ .free :: R) : False := by
  obtain ⟨k, hk⟩ : ∃ k, a' - 1 = k + 2 := ⟨a' - 3, by omega⟩
  rw [hk] at h
  cases v <;> simp [var3, O, List.replicate_succ] at h
theorem free_cons_head (c : ℕ) (X : List Sym) : ∃ T, F c ++ .free :: X = .free :: T := by
  cases c with
  | zero => exact ⟨X, rfl⟩
  | succ c => exact ⟨F c ++ .free :: X, by simp [F, List.replicate_succ]⟩
theorem hill_cons (m : ℕ) (hm : 1 ≤ m) (R : List Sym) :
    O m ++ Z m ++ R = .one :: (dk (bb (m - 1)) ++ .zero :: R) := by
  rw [← dk_bb, bb_hill m hm]; simp [dk, List.append_assoc]
theorem tail_hill_eq (t t' : List Sym) (u' : List Bool) (hu' : IsDyck u') (m : ℕ) (hm : 1 ≤ m)
    (htf : EndsF t') (h : t ++ .free :: (O m ++ Z m) = t' ++ dk u') : u' = bb m := by
  have h' : (t ++ [.free]) ++ dk (bb m) = t' ++ dk u' := by
    rw [dk_bb]; simpa [List.append_assoc] using h
  rcases List.append_eq_append_iff.mp h' with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · obtain ⟨l1, l2, hb, hl1, hl2⟩ := List.map_eq_append_iff.mp h2
    have hl2' : l2 = u' := dk_injective hl2
    subst hl2'
    rcases bb_dyck_suffix l1 l2 m hu' hb.symm with h0 | h0
    · subst h0
      exfalso
      have hl1' : l1 = bb m := by simpa using hb.symm
      rcases htf with htf | htf
      · rw [h1] at htf; simp at htf
      · have hl : as = dk (bb m) := by rw [← hl1, hl1']; rfl
        rw [h1, hl, List.getLast?_append, dk_last_zero (bb m) (bb_dp m (by omega))] at htf
        simp at htf
    · exact h0
  · cases bs with
    | nil => exact (dk_injective (by simpa using h2)).trans rfl
    | cons s bs' =>
      exfalso
      have hlast : (s :: bs').getLast? = some .free := by
        have hh := congrArg List.getLast? h1
        simp [List.getLast?_append] at hh
        simpa [List.getLast?_cons] using hh.symm
      obtain ⟨A', hA'⟩ := List.getLast?_eq_some_iff.mp hlast
      have hm : Sym.free ∈ dk u' := by rw [h2, hA']; simp
      exact free_not_mem_dk u' hm
theorem var3_vs_any (v : Bool) (c : ℕ) (w : List Bool) (hw : Dp w) (X Y : List Sym)
    (h : var3 v ++ X = F c ++ .one :: (dk w ++ Y)) : False := by
  obtain ⟨T, hT⟩ := dk_cons_one w hw
  rw [hT] at h
  rcases c with _ | _ | c <;> cases v <;> simp [var3, F, List.replicate_succ] at h
theorem hill_free_unique (m m' : ℕ) (X Y : List Sym)
    (h : O m ++ Z m ++ .free :: X = O m' ++ Z m' ++ .free :: Y) : X = Y := by
  exact (delimiter_unique (dk (bb m)) (dk (bb m')) X Y
    (MMN.Rules.free_not_mem_dk _) (MMN.Rules.free_not_mem_dk _)
    (by simpa [dk_bb, List.append_assoc] using h)).2
theorem hill_vs_101 (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m) (X Y : List Sym)
    (h : O k ++ Z m ++ X = .one :: .zero :: .one :: Y) : False := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rcases k' with _ | k' <;> simp [O, Z, List.replicate_succ] at h
theorem last_vs_dk (k m j : ℕ) (B U : List Sym) (hU : U.getLast? = some .free) (u : List Bool)
    (hu : Dp u) (T : List Sym)
    (h : O k ++ Z m ++ .free :: (B ++ U ++ O j) = .one :: .zero :: .zero :: .free :: (T ++ dk u)) :
    False := by
  have h1 := congrArg List.getLast? h
  have r1 : (Sym.one :: .zero :: .zero :: .free :: (T ++ dk u)).getLast? = some .zero := by
    rw [show Sym.one :: Sym.zero :: Sym.zero :: Sym.free :: (T ++ dk u) =
      ([.one, .zero, .zero, .free] ++ T) ++ dk u by simp, List.getLast?_append, dk_last_zero u hu]
    simp
  have l1 : (O k ++ Z m ++ .free :: (B ++ U ++ O j)).getLast? ≠ some .zero := by
    rw [show O k ++ Z m ++ .free :: (B ++ U ++ O j) = (O k ++ Z m ++ .free :: B ++ U) ++ O j by
      simp [List.append_assoc]]
    rcases j with _ | j
    · rw [show O 0 = [] from rfl, List.append_nil, List.getLast?_append, hU]; simp
    · rw [List.getLast?_append]; simp [O, List.getLast?_replicate]
  exact l1 (h1.trans r1)
theorem pat4_one_nofree {p : Fin n} {x : Finset (Fin n)} {r c : ℕ} {t : List Sym}
    (hn : 2 * x.card + 3 ≤ n) (h : pat4 p x r 1 c t) : Sym.free ∉ t := by
  obtain ⟨hr', ha', hs', hp', hnu', hav', hodd', h3'⟩ := h
  have hc' : c = ell x - 3 := by omega
  have hcount := mountain_free_count (x := x) (r := r) (a := 1)
    (T := F 2 ++ F c ++ t) (by omega)
    (by rw [hs']; simp [O, Z, bb, dk, F, List.replicate_succ, List.append_assoc])
  have hl : 3 ≤ ell x := by unfold ell; omega
  simp [F, List.count_append, List.count_replicate] at hcount
  intro hm; have := List.count_pos_iff.mpr hm; omega
theorem F_free_append (c : ℕ) (X : List Sym) : F c ++ .free :: X = F (c + 1) ++ X := by
  simp [F, List.replicate_succ']
theorem low_disjoint (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (hi : i ≤ 5) (hij : i < j) (h : MMN.Rules.Rel i v p x y)
    (h' : MMN.Rules.Rel j v' p x' y) : False := by
  have hc := img_compat i j v v' p x x' y hn hn' h h'
  obtain ⟨hi1, -⟩ := pat_index i p x (rel_pat i v p x y h)
  obtain ⟨-, hj9⟩ := pat_index j p x' (rel_pat j v' p x' y h')
  have hx : 2 * x.card < n := by omega
  have hx' : 2 * x'.card < n := by omega
  interval_cases i <;> interval_cases j <;> try omega
  · obtain ⟨u, hu, hd⟩ := disp1 hn h
    have hl : 3 ≤ ell x := by unfold ell; omega
    obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h'
    · have e : Z 1 ++ .free :: ((.free :: .free :: F (ell x - 3)) ++ .one :: dk u) =
          Z m ++ .free :: ((var3 v' ++ t) ++ .free :: (O (a - 1) ++ Z jj)) := by
        rw [← hC, hd, F3_split (ell x) hl]; rfl
      obtain ⟨-, et⟩ := zero_run_unique 1 m _ _ e
      cases v' <;> simp [var3] at et
    · exact head_ne hd hD (by decide)
  · obtain ⟨u, hu, hd⟩ := disp1 hn h
    have hl : 3 ≤ ell x := by unfold ell; omega
    obtain ⟨r, a, c, w, t, hx3, -, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3 h'
    · have e : Z 1 ++ .free :: (F (ell x - 1) ++ .one :: dk u) =
          Z m ++ .free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ .free :: (O (a - 1) ++ Z jj)) := by
        rw [← hC, hd, F_pred (ell x) (by omega)]; rfl
      obtain ⟨-, et⟩ := zero_run_unique 1 m _ _ e
      have e2 : F (ell x - 1) ++ .one :: dk u =
          F c ++ .one :: (dk w ++ .zero :: (t ++ .free :: (O (a - 1) ++ Z jj))) := by
        simpa [List.append_assoc] using et
      have := hx3.2.2.2.2.2.2.1
      have := (free_run_unique _ _ _ _ rfl rfl e2).1; omega
    · exact head_ne hd hD (by decide)
  · obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
    · obtain ⟨r', a', c, w, t', hx3, -, ⟨m', jj', hm', hmj', hC'⟩ | hD'⟩ := disp3 h'
      · obtain ⟨-, et⟩ := zero_run_unique m m' _ _ (hC.symm.trans hC')
        exact var3_vs_three v c hx3.2.2.2.2.2.2.1 w hx3.2.2.2.2.2.2.2 _ _
          (by simpa [List.append_assoc] using et)
      · exact head_ne (hC.trans (Z_head m hm _).choose_spec) hD' (by decide)
    · obtain ⟨r', a', c, w, t', hx3, -, ⟨m', jj', hm', hmj', hC'⟩ | hD'⟩ := disp3 h'
      · exact head_ne hD (hC'.trans (Z_head m' hm' _).choose_spec) (by decide)
      · have et := (List.cons.inj (hD.symm.trans hD')).2
        exact var3_vs_three v c hx3.2.2.2.2.2.2.1 w hx3.2.2.2.2.2.2.2 _ _
          (by simpa [List.append_assoc] using et)
  · obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
    · exact zero_ne_image (by omega) hn' h' hm hC
    · obtain ⟨r', a', c', t', hx4, hA | ⟨jj, hjj, hs, hp⟩⟩ := disp4 h'
      · have et := (List.cons.inj (hD.symm.trans hA)).2
        by_cases ha1 : a' = 1
        · subst ha1
          cases v
          · simp [var3, O, Z] at et
          · cases v'
            · rw [all_free_of_eq t _ t' (c' + 1) (pat4_one_nofree hn' hx4)
                (by simpa [var3, O, Z, F, List.replicate_succ, List.append_assoc] using et)] at hx2
              exact pat2_flat hx hx2
            · simp [var3, O, Z] at et
        · cases v <;> exact even_free_vs_odd _ a' hx4.2.1 hx4.2.2.2.2.2.2.1 ha1 _ _
            (by simpa [List.append_assoc] using et)
      · exact free_ne_marked hD hjj hs hp
  · obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
    · exact zero_ne_image (by omega) hn' h' hm hC
    · obtain ⟨r', u', a', c', w', t', hx5, -, hA | ⟨jj, hjj, hs, hp⟩⟩ := disp5 h'
      · obtain ⟨hr', hu', ha', hs', hp', hw', htf', hav', hodd', -⟩ := hx5
        have et := (List.cons.inj (hD.symm.trans hA)).2
        by_cases ha1 : a' = 1
        · subst ha1
          obtain ⟨T, hT⟩ := dk_cons_one w' hw'
          rw [hT] at et
          cases v <;> rcases c' with _ | _ | c' <;> simp [var3, O, Z, F, List.replicate_succ] at et
        · cases v <;> exact even_free_vs_odd _ a' ha' hodd' ha1 _ _
            (by simpa [List.append_assoc] using et)
      · exact free_ne_marked hD hjj hs hp
  · obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
    · exact zero_ne_image (by omega) hn' h' hm hC
    · obtain ⟨r', c, b, e, w, t', hx7, -, hd7⟩ := disp7 h'
      obtain ⟨T, hT⟩ := free_cons_head c (O b ++ Z b ++ F e ++ .one :: (dk w ++ .zero :: t'))
      rw [hT] at hd7
      have et := hD.symm.trans hd7
      cases v <;> simp [var3] at et
  · obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
    · exact zero_ne_image (by omega) hn' h' hm hC
    · obtain ⟨u9, c9, e9, hu9, hd9⟩ := disp9 h'
      have et := hD.symm.trans hd9
      cases v
      · simp [var3] at et
      · rcases c9 with _ | c9
        · obtain ⟨hr, ha, hs, hp, hnu, hav, heven⟩ := hx2
          have et' : t ++ .free :: (O (a - 1) ++ Z (a - 1)) =
              .free :: .one :: .zero :: (F e9 ++ .free :: dk u9) := by
            simpa [var3, F, List.append_assoc] using et
          rcases t with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, t3⟩⟩⟩
          · simp only [List.nil_append, List.cons.injEq, true_and] at et'
            have hm : Sym.free ∈ O (a - 1) ++ Z (a - 1) := by rw [et']; simp
            simp [O, Z, List.mem_replicate] at hm
          · simp at et'
          · simp at et'
          · simp only [List.cons_append, List.cons.injEq] at et'
            obtain ⟨rfl, rfl, rfl, -⟩ := et'
            have hv := x_free10 x hx r ([.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 3) t3
              (by rw [hs]; try simp [List.append_assoc])
            omega
        · simp [var3, F, List.replicate_succ] at et
  · obtain ⟨r, a, c, w, t, hx3, -, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3 h
    · exact zero_ne_image (by omega) hn' h' hm hC
    obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx3
    obtain ⟨r', a', c', t', hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h'
    swap
    · exact free_ne_marked hD hjj hs4 hp4
    obtain ⟨hr', ha', hs', hp', hnu', hav', hodd', h3'⟩ := hx4
    have et := (List.cons.inj (hD.symm.trans hA)).2
    obtain ⟨T, hT⟩ := dk_cons_one w hw
    have hv1 : ∀ A T, (sym x).rotate r = A ++ .free :: .one :: .zero :: T → False := by
      intro A T hA
      have := x_free10 x hx r A T hA
      omega
    interval_cases c
    · by_cases ha1 : a' = 1
      · subst ha1; rw [hT] at et; simp [F, O, Z] at et
      · have e1 : Sym.one :: (dk w ++ .zero :: (t ++ .free :: (O (a - 1) ++ Z (a - 1)))) =
            Sym.one :: (dk (bb (a' - 1 - 1)) ++ .zero :: (.free :: (var3 v' ++ F c' ++ t'))) := by
          rw [← hill_cons (a' - 1) (by omega)]; simpa [F, List.append_assoc] using et
        obtain ⟨-, et2⟩ := dyck_zero_unique w _ hw.1 (dyck_bb _) _ _ (List.cons.inj e1).2
        rcases t with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, t4⟩⟩⟩ <;> cases v' <;> simp [var3] at et2
        all_goals first
          | (have hm : Sym.free ∈ O (a - 1) ++ Z (a - 1) := by rw [et2]; simp
             simp [O, Z, List.mem_replicate] at hm)
          | (obtain ⟨rfl, rfl, rfl, -⟩ := et2
             apply hv1 ([.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 0 ++ [.free] ++ dk w ++ [.free]) t4
             rw [hs]; try simp [List.append_assoc]
             done)
          | (rcases t4 with _ | ⟨s4, t5⟩ <;> simp at et2
             obtain ⟨rfl, rfl, rfl, rfl, -⟩ := et2
             apply hv1 ([.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 0 ++ [.free] ++ dk w ++ [.free, .free]) t5
             rw [hs]; try simp [List.append_assoc]
             done)
          | (obtain ⟨-, et2⟩ := et2
             by_cases ha2 : a = 2
             · subst ha2
               simp [O, Z, F] at et2
               obtain ⟨rfl, rfl⟩ := et2
               have := nu_single x' hx' _ a' 2 ha' (by
                 rw [rotate_after_prefix x' r' (dk (bb a')) (F 3) (by rw [hs', dk_bb_pos a' ha']; simp [F, List.append_assoc])]
                 simp [F, List.replicate_succ])
               omega
             · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 2 := ⟨a - 3, by omega⟩
               rw [hk] at et2; simp [O, List.replicate_succ] at et2)
    · rw [hT] at et
      by_cases ha1 : a' = 1
      · subst ha1; cases v' <;> simp [F, O, Z, var3] at et
      · obtain ⟨k, hk⟩ : ∃ k, a' - 1 = k + 2 := ⟨a' - 3, by omega⟩
        rw [hk] at et; simp [F, O, List.replicate_succ] at et
  · obtain ⟨r, a, c, w, t, hx3, hy3, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3 h
    · exact zero_ne_image (by omega) hn' h' hm hC
    have hQ3 := Q_rule3 p x y hn r a c w t hx3 hy3
    have hnu := nu_pat3 p x hn r a c w t hx3
    obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx3
    obtain ⟨r', u', a', c', w', t', hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5 h'
    swap
    · exact free_ne_marked hD hjj hs5 hp5
    have hQ5 := Q_rule5 p x' y hn' r' u' a' c' w' t' hx5 hy5
    have hnu' := (nu_pat5_bounds p x' hn' r' u' a' c' w' t' hx5).1
    obtain ⟨hr', hu', ha', hs', hp', hw', htf', hav', hodd', hac', hex1, hex2⟩ := hx5
    have et := (List.cons.inj (hD.symm.trans hA)).2
    have hgx : ∀ s, s < a → gap (MMN.word x) s = nuV x := fun s hs =>
      gap_below_min x hx (by omega) s (by omega)
    obtain ⟨T, hT⟩ := dk_cons_one w hw
    interval_cases c
    · by_cases ha1 : a' = 1
      · subst ha1; rw [hT] at et; simp [F, O, Z] at et
      have e1 : Sym.one :: (dk w ++ .zero :: (t ++ .free :: (O (a - 1) ++ Z (a - 1)))) =
          Sym.one :: (dk (bb (a' - 1 - 1)) ++ .zero :: (.free ::
            ((F c' ++ .one :: (dk w' ++ .zero :: t')) ++ dk u'))) := by
        rw [← hill_cons (a' - 1) (by omega)]; simpa [F, List.append_assoc] using et
      obtain ⟨hwb, -⟩ := dyck_zero_unique w _ hw.1 (dyck_bb _) _ _ (List.cons.inj e1).2
      have hgw : hgt w = a' - 2 := by rw [hwb, height_bb]; omega
      have hsx : (sym x).rotate r = dk (bb a) ++ .free :: (dk w ++ .free :: t) := by
        rw [hs, dk_bb_pos a ha]; simp [F, List.append_assoc]
      have hrot := rotate_after_prefix x r _ _ hsx
      have hv := v1_le_block x hx _ w hw (.free :: t ++ dk (bb a)) (by rw [hrot]; simp)
      have hpos := height_pos w' hw'
      have ga := gap_of_Q x y (a - 1) (hgt w) hQ3
      have gb := gap_of_Q x' y (a' - 1) (hgt w') hQ5
      have a0 := ga 0
      have b0 := gb 0
      have a1 := ga (a - 1)
      have b1 := gb (a - 1)
      have := hgx 0 (by omega)
      have := hgx (a - 1) (by omega)
      have := gap_below_min x' hx' (by omega) 0 (by omega)
      have := gap_below_min x' hx' (by omega) (a - 1) (by omega)
      rw [hgw] at a0 a1
      split_ifs at a0 b0 a1 b1 <;> omega
    · by_cases ha1 : a' = 1
      swap
      · obtain ⟨k, hk⟩ : ∃ k, a' - 1 = k + 2 := ⟨a' - 3, by omega⟩
        rw [hk] at et; simp [F, O, List.replicate_succ] at et
      subst ha1
      rcases c' with _ | c'
      swap
      · simp [F, O, Z, List.replicate_succ] at et
      have e1 : dk w ++ .zero :: (t ++ .free :: (O (a - 1) ++ Z (a - 1))) =
          dk w' ++ .zero :: (t' ++ dk u') := by
        simpa [F, O, Z, List.append_assoc] using et
      obtain ⟨hww, et2⟩ := dyck_zero_unique w w' hw.1 hw'.1 _ _ e1
      subst hww
      have hu'eq := tail_hill_eq t t' u' hu' (a - 1) (by omega) htf' et2
      have hQ' : ∀ s, Q s (MMN.word x') + (if s ≤ a - 1 then 1 else 0) =
          Q s (MMN.word x) + (if s ≤ 0 then 1 else 0) := by
        intro s
        have h3 := hQ3 s
        have h5 := hQ5 s
        simp only [Nat.sub_self] at h5
        split_ifs at h3 h5 ⊢ <;> omega
      have hg := gap_of_Q x x' (a - 1) 0 hQ'
      have g0 := hg 0
      have g1 := hg (a - 1 - 1)
      have g2 := hg (a - 1)
      have := hgx 0 (by omega)
      have := hgx (a - 1 - 1) (by omega)
      have := hgx (a - 1) (by omega)
      have hN' : nuV x' = nuV x + 1 := by
        change gap (MMN.word x') 0 = gap (MMN.word x) 0 + 1
        split_ifs at g0 <;> omega
      obtain ⟨hv23, hvv⟩ := v23_of_gaps x' hx' (a - 1) (by omega) (by omega)
        (by split_ifs at g1 <;> omega) (by split_ifs at g2 <;> omega)
      exact hex1 ⟨rfl, rfl, hv23, by rw [hvv, hu'eq]⟩
  · obtain ⟨r, a, c, w, t, hx3, -, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3 h
    · exact zero_ne_image (by omega) hn' h' hm hC
    · obtain ⟨r', c7, b, e, w7, t7, hx7, -, hd7⟩ := disp7 h'
      obtain ⟨T, hT⟩ := free_cons_head c7 (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))
      rw [hT] at hd7
      have et := hD.symm.trans hd7
      obtain ⟨T2, hT2⟩ := dk_cons_one w hx3.2.2.2.2.2.2.2
      have hc := hx3.2.2.2.2.2.2.1
      rw [hT2] at et
      interval_cases c <;> simp [F] at et
  · obtain ⟨r, a, c, w, t, hx3, -, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3 h
    · exact zero_ne_image (by omega) hn' h' hm hC
    · obtain ⟨u9, c9, e9, hu9, hd9⟩ := disp9 h'
      have et := hD.symm.trans hd9
      obtain ⟨T2, hT2⟩ := dk_cons_one w hx3.2.2.2.2.2.2.2
      have hc := hx3.2.2.2.2.2.2.1
      rw [hT2] at et
      interval_cases c <;> rcases c9 with _ | c9 <;> simp [F, List.replicate_succ] at et
  · obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h <;>
    obtain ⟨r', u', a', c', w', t', hx5, hy5, hA' | ⟨jj', hjj', hs5, hp5⟩⟩ := disp5 h'
    · have et := hill_free_unique _ _ _ _ (List.cons.inj (hA.symm.trans hA')).2
      exact var3_vs_any v c' w' hx5.2.2.2.2.2.1 (F c ++ t) (.zero :: (t' ++ dk u'))
        (by simpa [List.append_assoc] using et)
    · exact free_ne_marked hA hjj' hs5 hp5
    · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs4 hp4
      obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
        (Z (a - 1) ++ .free :: ((var3 v ++ F c ++ t) ++ [.free] ++ O jj))
      exact head_ne hA' (hh.trans (by rw [List.append_assoc, hT])) (by decide)
    · obtain ⟨-, -, e⟩ := marked_hill_unique y p r r' (a - 1) (a' - 1) jj jj' [.free]
        (dk u' ++ [.free]) _ _ hjj hjj' hs4 hs5 hp4 hp5
      exact var3_vs_any v c' w' hx5.2.2.2.2.2.1 (F c ++ (t ++ [.free]))
        (.zero :: (t' ++ (dk u' ++ [.free]))) (by simpa [List.append_assoc] using e)
  · obtain ⟨T6, hT6⟩ := image6_display v' p x' y h'
    obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h
    · exact head_ne hA hT6 (by decide)
    · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs4 hp4
      have hodd := hx4.2.2.2.2.2.2.1
      exact hill_vs_101 (a - 1 - jj) (a - 1) (by omega) (by omega) _ _ (hh.symm.trans hT6)
  · obtain ⟨r7, c7, b, e, w7, t7, hx7, -, hd7⟩ := disp7 h'
    obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h
    swap
    · exact free_ne_marked hd7 hjj hs4 hp4
    have et := (List.cons.inj (hA.symm.trans hd7)).2
    by_cases ha1 : a = 1
    swap
    · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by have := hx4.2.1; omega⟩
      rw [hk] at et; simp [O, List.replicate_succ] at et
    subst ha1
    have et2 := (List.cons.inj (show Sym.free :: (var3 v ++ F c ++ t) = Sym.free ::
      (F c7 ++ .free :: (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))) from et)).2
    cases v
    · obtain ⟨T, hT⟩ := free_cons_head c7 (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))
      rw [hT] at et2; simp [var3] at et2
    · rcases c7 with _ | c7
      · have hb : 2 ≤ b := by have := hx7.2.2.2.2.2.2; omega
        obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
        simp [var3, F, O, List.replicate_succ] at et2
      · obtain ⟨T, hT⟩ := free_cons_head c7 (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))
        rw [show F (c7 + 1) = .free :: F c7 by simp [F, List.replicate_succ], List.cons_append, hT]
          at et2
        simp [var3] at et2
  · obtain ⟨u8, T8, hu8, hd8⟩ := disp8 h'
    obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h
    · exact head_ne hA hd8 (by decide)
    · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs4 hp4
      exact last_vs_dk _ _ jj _ [.free] rfl u8 hu8 T8 (hh.symm.trans hd8)
  · obtain ⟨u9, c9, e9, hu9, hd9⟩ := disp9 h'
    obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h
    swap
    · exact free_ne_marked hd9 hjj hs4 hp4
    have et := (List.cons.inj (hA.symm.trans hd9)).2
    by_cases ha1 : a = 1
    swap
    · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by have := hx4.2.1; omega⟩
      rw [hk] at et; simp [O, List.replicate_succ] at et
    subst ha1
    have hnf := pat4_one_nofree hn hx4
    have et2 := (List.cons.inj (show Sym.free :: (var3 v ++ F c ++ t) = Sym.free ::
      (F c9 ++ .one :: .zero :: .free :: .one :: .zero :: (F e9 ++ .free :: dk u9)) from et)).2
    cases v <;> rcases c9 with _ | _ | c9
    · have e3 : F c ++ t = Sym.one :: Sym.zero :: (F e9 ++ Sym.free :: dk u9) := by
        simpa [var3, F, List.append_assoc] using et2
      have h2 := all_free_of_eq (Sym.one :: Sym.zero :: F e9) (dk u9) t c hnf (by rw [e3]; rfl)
      simp [F, List.replicate_succ] at h2
    · simp [var3, F] at et2
    · simp [var3, F, List.replicate_succ] at et2
    · simp [var3, F] at et2
    · have e3 : F c ++ t = Sym.free :: Sym.one :: Sym.zero :: (F e9 ++ Sym.free :: dk u9) := by
        simpa [var3, F, List.append_assoc] using et2
      have h2 := all_free_of_eq (Sym.free :: Sym.one :: Sym.zero :: F e9) (dk u9) t c hnf
        (by rw [e3]; rfl)
      simp [F, List.replicate_succ] at h2
    · simp [var3, F, List.replicate_succ] at et2
  · obtain ⟨T6, hT6⟩ := image6_display v' p x' y h'
    obtain ⟨r, u, a, c, w, t, hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5 h
    · exact head_ne hA hT6 (by decide)
    · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs5 hp5
      have hodd := hx5.2.2.2.2.2.2.2.2.1
      exact hill_vs_101 (a - 1 - jj) (a - 1) (by omega) (by omega) _ _ (hh.symm.trans hT6)
  · obtain ⟨r7, c7, b, e, w7, t7, hx7, hy7, hd7⟩ := disp7 h'
    obtain ⟨r, u, a, c, w, t, hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5 h
    swap
    · exact free_ne_marked hd7 hjj hs5 hp5
    have hQ5 := Q_rule5 p x y hn r u a c w t hx5 hy5
    have hQ7 := Q_rule7 p x' y hn' r7 c7 b e w7 t7 hx7 hy7
    have hsrc := source7 p x' hn' r7 c7 b e w7 t7 hx7
    obtain ⟨hr, hu, ha, hs, hp, hw, htf, hav, hodd, hac, hex1, hex2⟩ := hx5
    obtain ⟨hr7, hs7, hp7, hw7, hv7, hb7, hcb⟩ := hx7
    have et := (List.cons.inj (hA.symm.trans hd7)).2
    by_cases ha1 : a = 1
    swap
    · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by omega⟩
      rw [hk] at et; simp [O, List.replicate_succ] at et
    subst ha1
    have hbpos : 0 < b := by rw [hb7]; exact vv2_pos x' hx' hv7
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have et2 := (List.cons.inj (show Sym.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ dk u) =
      Sym.free :: (F c7 ++ .free :: (O (b' + 1) ++ Z (b' + 1) ++ F e ++ .one ::
        (dk w7 ++ .zero :: t7))) from et)).2
    rw [F_free_append, show O (b' + 1) ++ Z (b' + 1) ++ F e ++ Sym.one :: (dk w7 ++ Sym.zero :: t7) =
      Sym.one :: (dk (bb b') ++ Sym.zero :: (F e ++ Sym.one :: (dk w7 ++ Sym.zero :: t7))) by
        rw [List.append_assoc, hill_cons (b' + 1) (by omega), Nat.add_sub_cancel]] at et2
    have e3 : F c ++ .one :: (dk w ++ .zero :: (t ++ dk u)) =
        F (c7 + 1) ++ .one :: (dk (bb b') ++ .zero :: (F e ++ .one :: (dk w7 ++ .zero :: t7))) := by
      simpa [List.append_assoc] using et2
    obtain ⟨hcc, et3⟩ := free_run_unique c (c7 + 1) _ _ rfl rfl e3
    obtain ⟨hwb, -⟩ := dyck_zero_unique w (bb b') hw.1 (dyck_bb b') _ _ (List.cons.inj et3).2
    have hb'1 : 1 ≤ b' := by
      rcases b' with _ | b'
      · obtain ⟨T, hT⟩ := dk_cons_one w hw
        rw [hwb] at hT; simp [bb, dk] at hT
      · omega
    have hgw : hgt w = b' := by rw [hwb, height_bb]
    have hR : Good (dk w7 ++ (dk (bb (b' + 1)) ++ t7)) :=
      good_append _ _ (good_dk _ hw7.1) (good_append _ _ (good_dk _ (dyck_bb _)) hsrc.1)
    have hv1 : vv x' 1 ≤ 1 := by
      have := height_at_least_min x' hx' (bb 1) (bb_dp 1 (by omega)) _ hR (by
        intro s
        rw [SQ_append _ _ _ (good_dk _ hw7.1), SQ_append _ _ _ (good_dk _ (dyck_bb _)), SQ_dk,
          SQ_dk, hsrc.2 s]
        ring)
      simpa using this
    have h3 := height_at_least_third x' hx' hv7 (b' + 1) hb7 w7 hw7 t7 hsrc.1 hsrc.2
    obtain ⟨hN3, h23⟩ := hv7
    have hQ' : ∀ s, Q s (MMN.word x) + (if s ≤ b' then 1 else 0) =
        Q s (MMN.word x') + (if s ≤ hgt w7 then 1 else 0) := by
      intro s
      have h5 := hQ5 s
      have h7 := hQ7 s
      rw [hgw] at h5
      split_ifs at h5 h7 ⊢ <;> omega
    have hg := gap_of_Q x' x b' (hgt w7) hQ'
    have g0 := hg 0
    have g1 := hg (b' - 1)
    have g2 := hg b'
    have := gap_below_second x' hx' (by omega) (b' - 1) (by omega)
    have := gap_below_second x' hx' (by omega) b' (by omega)
    have := gap_from_first x' hx' (by omega) b' (by omega)
    have hN : nuV x = nuV x' := by
      change gap (MMN.word x) 0 = gap (MMN.word x') 0
      split_ifs at g0 <;> omega
    obtain ⟨hv23, hvv⟩ := v23_of_gaps x hx b' hb'1 (by omega)
      (by split_ifs at g1 <;> omega) (by split_ifs at g2 <;> omega)
    rcases hex2 with h2 | h2
    · exact h2 ⟨rfl, hv23, by rw [hvv, hwb]⟩
    · omega
  · obtain ⟨u8, T8, hu8, hd8⟩ := disp8 h'
    obtain ⟨r, u, a, c, w, t, hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5 h
    · exact head_ne hA hd8 (by decide)
    · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs5 hp5
      exact last_vs_dk _ _ jj _ (dk u ++ [.free]) (by simp) u8 hu8 T8 (hh.symm.trans hd8)
  · obtain ⟨u9, c9, e9, hu9, hd9⟩ := disp9 h'
    obtain ⟨r, u, a, c, w, t, hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5 h
    swap
    · exact free_ne_marked hd9 hjj hs5 hp5
    have et := (List.cons.inj (hA.symm.trans hd9)).2
    by_cases ha1 : a = 1
    swap
    · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by have := hx5.2.2.1; omega⟩
      rw [hk] at et; simp [O, List.replicate_succ] at et
    subst ha1
    have et2 := (List.cons.inj (show Sym.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ dk u) =
      Sym.free :: (F c9 ++ .one :: .zero :: .free :: .one :: .zero :: (F e9 ++ .free :: dk u9))
      from et)).2
    have e3 : F c ++ .one :: (dk w ++ .zero :: (t ++ dk u)) =
        F c9 ++ .one :: (.zero :: .free :: .one :: .zero :: (F e9 ++ .free :: dk u9)) := by
      simpa [List.append_assoc] using et2
    have e4 := (List.cons.inj (free_run_unique c c9 _ _ rfl rfl e3).2).2
    obtain ⟨T, hT⟩ := dk_cons_one w hx5.2.2.2.2.2.1
    rw [hT] at e4
    simp at e4
theorem dom_disjoint (i j : ℕ) (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hi : Pat i p x) (hj : Pat j p x) : i = j :=
  (dom_disjoint_reduction i j p x hi hj).elim id fun h => dom_odd_proved i j p x hn h.1 h.2 hi hj
theorem img_not_dom (i j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : MMN.Rules.Rel i v p x y) : ¬ Pat j p y := by
  by_cases hi : i ≤ 5
  · exact low_not_dom i j v p x y hn hi h
  have := (pat_index i p x (rel_pat i v p x y h)).2
  interval_cases i
  · obtain ⟨_, h⟩ := image6_display v p x y h; exact no_pat_one_zero_one j p y _ h
  · obtain ⟨_, h⟩ := image7_display v p x y h; exact no_pat_free_free j p y _ h
  · obtain ⟨_, h⟩ := image8_display v p x y h; exact no_pat_one_zero_zero_free j p y _ h
  · obtain ⟨_, h⟩ := image9_display v p x y h; exact no_pat_free_free j p y _ h
theorem img_disjoint (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n) (h : MMN.Rules.Rel i v p x y)
    (h' : MMN.Rules.Rel j v' p x' y) : i = j := by
  wlog hij : i < j
  · by_cases he : i = j
    · exact he
    · exact (this j i v' v p x' x y hn' hn h' h (by omega)).symm
  by_cases hi : i ≤ 5
  · exact (low_disjoint i j v v' p x x' y hn hn' hi hij h h').elim
  · exact image_high_disjoint i j v v' p x x' y hn hn' (by omega) (by omega) h h'
end MMN.Disj
