import MMNPart
import MMNGliderAll
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing List
variable {n : ℕ} [NeZero n] (x y : Finset (Fin n)) (p : Fin n)
inductive Sym
  | one
  | zero
  | free
  deriving DecidableEq, Repr
noncomputable def symAt (x : Finset (Fin n)) (j : Fin n) : Sym := by
  classical
  exact if j ∈ x then .one else if j ∈ fac x then .zero else .free
noncomputable def sym (x : Finset (Fin n)) : List Sym := ofFn (symAt x)
def dk (u : List Bool) : List Sym := u.map fun b => if b then .one else .zero
def O (m : ℕ) : List Sym := replicate m .one
def Z (m : ℕ) : List Sym := replicate m .zero
def F (m : ℕ) : List Sym := replicate m .free
def bb (b : ℕ) : List Bool := replicate b true ++ replicate b false
def ell (x : Finset (Fin n)) : ℕ := n - 2 * x.card
def hits (p : Fin n) (r lo hi : ℕ) : Prop := ∃ j, lo ≤ j ∧ j < hi ∧ ((r + j : ℕ) : Fin n) = p
def Dp (u : List Bool) : Prop := IsDyck u ∧ u ≠ []
def EndsF (t : List Sym) : Prop := t = [] ∨ t.getLast? = some .free
def V23 (x : Finset (Fin n)) : Prop := 3 ≤ nuV x ∧ vv x 2 < vv x 3
def var3 (v : Bool) : List Sym := if v then [.free, .one, .zero] else [.one, .zero, .free]
def pat1 (p : Fin n) (x : Finset (Fin n)) (r : ℕ) (u : List Bool) : Prop :=
  r < n ∧ Dp u ∧ (sym x).rotate r = dk u ++ [.free, .one, .zero] ++ F (ell x - 1) ∧
    hits p r u.length (u.length + 1)
def img1 (x : Finset (Fin n)) (u : List Bool) : List Sym :=
  dk u ++ [.zero, .free, .free] ++ F (ell x - 2) ++ [.one]
def pat2 (p : Fin n) (x : Finset (Fin n)) (r a : ℕ) (t : List Sym) : Prop :=
  r < n ∧ 1 ≤ a ∧ (sym x).rotate r = [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 3 ++ t ∧
    hits p r a (2 * a) ∧ 2 ≤ nuV x ∧ a = vv x 1 ∧ a % 2 = 0
def img2 (v : Bool) (a : ℕ) (t : List Sym) : List Sym :=
  [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ var3 v ++ t
def pat3 (p : Fin n) (x : Finset (Fin n)) (r a c : ℕ) (w : List Bool) (t : List Sym) : Prop :=
  r < n ∧ 1 ≤ a ∧
    (sym x).rotate r = [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F c ++ [.free] ++ dk w ++
      [.free] ++ t ∧
    hits p r a (2 * a) ∧ a = vv x 1 ∧ a % 2 = 0 ∧ c ≤ 1 ∧ Dp w
def img3 (a c : ℕ) (w : List Bool) (t : List Sym) : List Sym :=
  [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ F c ++ [.one] ++ dk w ++ [.zero] ++ t
def pat4 (p : Fin n) (x : Finset (Fin n)) (r a c : ℕ) (t : List Sym) : Prop :=
  r < n ∧ 1 ≤ a ∧
    (sym x).rotate r = [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 3 ++ F c ++ t ∧
    hits p r 0 a ∧ 2 ≤ nuV x ∧ a = vv x 1 ∧ a % 2 = 1 ∧ (3 ≤ a ∨ c = ell x - 3)
def img4 (v : Bool) (a c : ℕ) (t : List Sym) : List Sym :=
  [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ var3 v ++ F c ++ t
def pat5 (p : Fin n) (x : Finset (Fin n)) (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool)
    (t : List Sym) : Prop :=
  r < n ∧ IsDyck u ∧ 1 ≤ a ∧
    (sym x).rotate r = dk u ++ [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F c ++ [.free] ++
      dk w ++ [.free] ++ t ∧
    hits p r u.length (u.length + a) ∧ Dp w ∧ EndsF t ∧ a = vv x 1 ∧ a % 2 = 1 ∧ (a = 1 ∨ c ≤ 1) ∧
    ¬ (a = 1 ∧ c = 0 ∧ V23 x ∧ u = bb (vv x 2)) ∧
    (¬ (a = 1 ∧ V23 x ∧ w = bb (vv x 2)) ∨ (c = 0 ∧ w = [true, false]))
def img5 (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym) : List Sym :=
  dk u ++ [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ F c ++ [.one] ++ dk w ++ [.zero] ++ t
def pat6 (p : Fin n) (x : Finset (Fin n)) (r b : ℕ) (w : List Bool) (t : List Sym) : Prop :=
  r < n ∧ 1 ≤ b ∧
    (sym x).rotate r = [.one] ++ O (b - 1) ++ Z (b - 1) ++ [.zero] ++ [.one, .zero, .free] ++
      dk w ++ [.free] ++ t ∧
    hits p r (2 * b) (2 * b + 1) ∧ Dp w ∧ EndsF t ∧ V23 x ∧ b = vv x 2
def img6 (b : ℕ) (w : List Bool) (t : List Sym) : List Sym :=
  [.free] ++ O (b - 1) ++ Z (b - 1) ++ [.free] ++ [.one, .zero, .one] ++ dk w ++ [.zero] ++ t
def pat7 (p : Fin n) (x : Finset (Fin n)) (r c b e : ℕ) (w : List Bool) (t : List Sym) : Prop :=
  r < n ∧
    (sym x).rotate r = [.one, .zero] ++ F c ++ [.free] ++ O b ++ Z b ++ F e ++ [.free] ++ dk w ++
      [.free] ++ t ∧
    hits p r 0 1 ∧ Dp w ∧ V23 x ∧ b = vv x 2 ∧ (2 ≤ b ∨ 1 ≤ c)
def img7 (c b e : ℕ) (w : List Bool) (t : List Sym) : List Sym :=
  [.free, .free] ++ F c ++ [.free] ++ O b ++ Z b ++ F e ++ [.one] ++ dk w ++ [.zero] ++ t
def pat8 (p : Fin n) (x : Finset (Fin n)) (r : ℕ) (u : List Bool) (c b e : ℕ) : Prop :=
  r < n ∧ Dp u ∧ 1 ≤ b ∧
    (sym x).rotate r = dk u ++ [.one, .zero, .free] ++ F c ++ [.one] ++ O (b - 1) ++ Z (b - 1) ++
      [.zero] ++ F e ++ [.free] ∧
    hits p r u.length (u.length + 1) ∧ V23 x ∧ b = vv x 2 ∧ (2 ≤ b ∨ c = 1)
def img8 (u : List Bool) (c b e : ℕ) : List Sym :=
  dk u ++ [.one, .zero, .zero] ++ F c ++ [.free] ++ O (b - 1) ++ Z (b - 1) ++ [.free] ++ F e ++
    [.one]
def pat9 (p : Fin n) (x : Finset (Fin n)) (r : ℕ) (u : List Bool) (c e : ℕ) : Prop :=
  r < n ∧ Dp u ∧
    (sym x).rotate r = dk u ++ [.one, .zero] ++ F c ++ F 3 ++ [.one, .zero] ++ F e ++ [.free] ∧
    hits p r u.length (u.length + 1) ∧ 3 ≤ nuV x ∧ 1 < vv x 3
def img9 (u : List Bool) (c e : ℕ) : List Sym :=
  dk u ++ [.free, .free] ++ F c ++ [.one, .zero, .free] ++ [.one, .zero] ++ F e ++ [.free]
def Pat (i : ℕ) (p : Fin n) (x : Finset (Fin n)) : Prop :=
  match i with
  | 1 => ∃ r u, pat1 p x r u
  | 2 => ∃ r a t, pat2 p x r a t
  | 3 => ∃ r a c w t, pat3 p x r a c w t
  | 4 => ∃ r a c t, pat4 p x r a c t
  | 5 => ∃ r u a c w t, pat5 p x r u a c w t
  | 6 => ∃ r b w t, pat6 p x r b w t
  | 7 => ∃ r c b e w t, pat7 p x r c b e w t
  | 8 => ∃ r u c b e, pat8 p x r u c b e
  | 9 => ∃ r u c e, pat9 p x r u c e
  | _ => False
def Rel (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n)) : Prop :=
  match i with
  | 1 => ∃ r u, pat1 p x r u ∧ (sym y).rotate r = img1 x u
  | 2 => ∃ r a t, pat2 p x r a t ∧ (sym y).rotate r = img2 v a t
  | 3 => ∃ r a c w t, pat3 p x r a c w t ∧ (sym y).rotate r = img3 a c w t
  | 4 => ∃ r a c t, pat4 p x r a c t ∧ (sym y).rotate r = img4 v a c t
  | 5 => ∃ r u a c w t, pat5 p x r u a c w t ∧ (sym y).rotate r = img5 u a c w t
  | 6 => ∃ r b w t, pat6 p x r b w t ∧ (sym y).rotate r = img6 b w t
  | 7 => ∃ r c b e w t, pat7 p x r c b e w t ∧ (sym y).rotate r = img7 c b e w t
  | 8 => ∃ r u c b e, pat8 p x r u c b e ∧ (sym y).rotate r = img8 u c b e
  | 9 => ∃ r u c e, pat9 p x r u c e ∧ (sym y).rotate r = img9 u c e
  | _ => False
@[simp] theorem sym_length : (sym x).length = n := by
  simp [sym]
@[simp] theorem symAt_one (j : Fin n) : symAt x j = .one ↔ j ∈ x := by
  unfold symAt; split_ifs <;> simp_all
@[simp] theorem symAt_zero (j : Fin n) : symAt x j = .zero ↔ j ∉ x ∧ j ∈ fac x := by
  unfold symAt; split_ifs <;> simp_all
@[simp] theorem symAt_free (j : Fin n) : symAt x j = .free ↔ j ∉ x ∧ j ∉ fac x := by
  unfold symAt; split_ifs <;> simp_all
theorem sym_word : (sym x).map (fun s => decide (s = .one)) = word x := by
  classical
  simp [sym, word, map_ofFn, Function.comp_def]
theorem sym_word_rotate (r : ℕ) : ((sym x).rotate r).map (fun s => decide (s = .one)) = (word x).rotate r := by
  rw [map_rotate, sym_word]
theorem sym_injective : Function.Injective (sym : Finset (Fin n) → List Sym) := fun x y h => by
  ext j; simpa using congrArg (· = .one) (congrFun (ofFn_injective h) j)
def ones (s : List Sym) : ℕ := (s.map fun a => if a = .one then 1 else 0).sum
@[simp] theorem ones_nil : ones [] = 0 := rfl
@[simp] theorem ones_cons (a : Sym) (s : List Sym) : ones (a :: s) = (if a = .one then 1 else 0) + ones s := by simp [ones]
@[simp] theorem ones_append (s t : List Sym) : ones (s ++ t) = ones s + ones t := by
  simp [ones]
@[simp] theorem ones_replicate (a : Sym) (m : ℕ) : ones (replicate m a) = m * (if a = .one then 1 else 0) := by simp [ones]
@[simp] theorem ones_O (m : ℕ) : ones (O m) = m := by simp [O]
@[simp] theorem ones_Z (m : ℕ) : ones (Z m) = 0 := by simp [Z]
@[simp] theorem ones_F (m : ℕ) : ones (F m) = 0 := by simp [F]
@[simp] theorem ones_var3 (v : Bool) : ones (var3 v) = 1 := by cases v <;> simp [var3]
@[simp] theorem ones_rotate (s : List Sym) (r : ℕ) : ones (s.rotate r) = ones s := by
  exact ((s.rotate_perm r).map _).sum_eq
@[simp] theorem ones_sym : ones (sym x) = x.card := by
  classical
  simp [ones, sym, map_ofFn, Function.comp_def, sum_ofFn]
def Compatible (a b : Sym) : Prop :=
  ¬ (a = .one ∧ b = .zero) ∧ ¬ (a = .zero ∧ b = .one)
@[simp] theorem compatible_self (a : Sym) : Compatible a a := by cases a <;> simp [Compatible]
theorem forall₂_rotate {α β : Type*} {R : α → β → Prop} {s : List α} {t : List β} (h : List.Forall₂ R s t) (r : ℕ) : List.Forall₂ R (s.rotate r) (t.rotate r) := by
  rw [rotate_eq_drop_append_take_mod, rotate_eq_drop_append_take_mod, ← h.length_eq]
  exact rel_append (forall₂_drop _ h) (forall₂_take _ h)
theorem forall₂_unrotate {α β : Type*} {R : α → β → Prop} {s : List α} {t : List β} (r : ℕ) (h : List.Forall₂ R (s.rotate r) (t.rotate r)) : List.Forall₂ R s t := by
  have hl : s.length = t.length := by simpa using h.length_eq
  rcases s.length.eq_zero_or_pos with h0 | h0
  · rw [length_eq_zero_iff.1 h0, length_eq_zero_iff.1 (by omega : t.length = 0)]; simp
  · have := forall₂_rotate h (s.length * r - r)
    rwa [rotate_rotate, rotate_rotate, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left r h0),
      rotate_length_mul, hl, rotate_length_mul] at this
theorem disjoint_of_compatible (hx : 2 * x.card < n) (hy : 2 * y.card < n) (h : List.Forall₂ Compatible (sym x) (sym y)) : Disjoint x (fac y) ∧ Disjoint y (fac x) := by
  have hj (j : Fin n) : Compatible (symAt x j) (symAt y j) := by
    simpa [sym] using h.get (i := j) (by simp) (by simp)
  have hX := disjoint_fac x hx; have hY := disjoint_fac y hy
  simp_all [Finset.disjoint_left, Compatible]
  exact ⟨fun j a b => (hj j).1 a (hY · b) b, fun j a b => (hj j).2 (hX · b) b a⟩
theorem rule_card (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (h : Rel i v p x y) : y.card = x.card := by
  unfold Rel at h
  split at h <;> try contradiction
  all_goals
    obtain ⟨r, h⟩ := h
    simp only [pat1, pat2, pat3, pat4, pat5, pat6, pat7, pat8, pat9] at h
    casesm* ∃ _, _, _ ∧ _
    have h1 := congrArg ones ‹(sym x).rotate r = _›
    have h2 := congrArg ones ‹(sym y).rotate r = _›
    simp [img1, img2, img3, img4, img5, img6, img7, img8, img9] at h1 h2
    omega
@[simp] theorem compatible_prefix (s t u : List Sym) : List.Forall₂ Compatible (s ++ t) (s ++ u) ↔ List.Forall₂ Compatible t u := by
  induction s <;> simp [*]
theorem rule_conn (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (h : Rel i v p x y) : Disjoint x (fac y) ∧ Disjoint y (fac x) := by
  have hc := rule_card i v p x y hn h
  apply disjoint_of_compatible x y (by omega) (by omega)
  unfold Rel at h
  split at h <;> try contradiction
  all_goals
    obtain ⟨r, h⟩ := h
    simp only [pat1, pat2, pat3, pat4, pat5, pat6, pat7, pat8, pat9] at h
    casesm* ∃ _, _, _ ∧ _
    apply forall₂_unrotate r
    rw [‹(sym x).rotate r = _›, ‹(sym y).rotate r = _›]
  · rw [show ell x - 1 = (ell x - 2) + 1 by unfold ell; omega]
    simp [img1, F, replicate_add, forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  all_goals cases v <;> simp [img2, img3, img4, img5, img6, img7, img8, img9, F, var3, forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
theorem cast_cancel {r r' j : ℕ} (hr : r < n) (hr' : r' < n) (h : ((r + j : ℕ) : Fin n) = ((r' + j : ℕ) : Fin n)) : r = r' := by
  push_cast at h
  simpa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using congrArg Fin.val (add_right_cancel h)
theorem pat1_anchor (p : Fin n) (x x' : Finset (Fin n)) (r r' : ℕ) (u u' : List Bool) (he : ell x = ell x') (hx : pat1 p x r u) (hx' : pat1 p x' r' u') : u.length = u'.length ∧ r = r' := by
  obtain ⟨hr, -, hs, j, _, _, rfl⟩ := hx
  obtain ⟨hr', -, hs', j', _, _, hj'⟩ := hx'
  have h1 := congrArg length hs
  have h2 := congrArg length hs'
  simp only [length_rotate, sym_length, length_append, dk, length_map,
    length_cons, length_nil, F, length_replicate] at h1 h2
  obtain rfl : j' = j := by omega
  exact ⟨by omega, cast_cancel hr hr' hj'.symm⟩
theorem rule_unique_one (v : Bool) (p : Fin n) (x y y' : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (h : Rel 1 v p x y) (h' : Rel 1 v p x y') : y = y' := by
  obtain ⟨r, u, hx, hy⟩ := h
  obtain ⟨r', u', hx', hy'⟩ := h'
  obtain ⟨-, rfl⟩ := pat1_anchor p x x r r' u u' rfl hx hx'
  apply sym_injective
  apply rotate_injective r
  simp only [hy, hy', img1, append_cancel_right (append_cancel_right (hx.2.2.1.symm.trans hx'.2.2.1))]
theorem rule_inj_one (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n) (h : Rel 1 v p x y) (h' : Rel 1 v' p x' y) : x = x' := by
  have hc : x.card = x'.card := (rule_card 1 v p x y hn h).symm.trans
    (rule_card 1 v' p x' y hn' h')
  have he : ell x = ell x' := by simp only [ell, hc]
  obtain ⟨r, u, hx, hy⟩ := h
  obtain ⟨r', u', hx', hy'⟩ := h'
  obtain ⟨-, rfl⟩ := pat1_anchor p x x' r r' u u' he hx hx'
  have hh := hy.symm.trans hy'
  simp only [img1, he] at hh
  apply sym_injective
  apply rotate_injective r
  simp only [hx.2.2.1, hx'.2.2.1, append_cancel_right (append_cancel_right (append_cancel_right hh)), he]
def readBits (s : List Sym) : List Bool := s.map fun a => decide (a = .one)
@[simp] theorem readBits_dk (u : List Bool) : readBits (dk u) = u := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp_all [readBits, dk]
@[simp] theorem readBits_F (m : ℕ) : readBits (F m) = replicate m false := by
  simp [readBits, F]
@[simp] theorem readBits_append (s t : List Sym) : readBits (s ++ t) = readBits s ++ readBits t := by simp [readBits]
@[simp] theorem readBits_cons (a : Sym) (s : List Sym) : readBits (a :: s) = decide (a = .one) :: readBits s := rfl
@[simp] theorem readBits_nil : readBits [] = [] := rfl
theorem psi_eq_of_Q_eq (a b : List Bool) (hl : a.length = b.length) (hq : ∀ s, Q s a = Q s b) : psi (Vl a) = psi (Vl b) := by
  simp only [Vl, show gap a = gap b from funext fun s => by simp only [gap, hq], hl]
theorem Q_eq_of_rc_eq (a b : List Bool) (h0 : a.count true = b.count true) (h1 : rc a = rc b) (s : ℕ) : Q s a = Q s b := by
  cases s
  exacts [h0, by simp only [Q, Function.iterate_succ_apply, h1]]
@[simp] theorem r10_falses (m : ℕ) : r10 (replicate m false) = replicate m false := by
  induction m <;> simp_all [replicate_succ]
theorem r10_falses_append (m : ℕ) (l : List Bool) : r10 (replicate m false ++ l) = replicate m false ++ r10 l := by
  induction m <;> simp_all [replicate_succ]
theorem rc_rule9 (u : List Bool) (hu : IsDyck u) (c e : ℕ) : rc (u ++ [true, false] ++ replicate c false ++ [false, false, false] ++
      [true, false] ++ replicate e false ++ [false]) =
    rc (u ++ [false, false] ++ replicate c false ++ [true, false, false] ++
      [true, false] ++ replicate e false ++ [false]) := by
  rw [rc_of_not _ (by rw [getLast?_append]; simp),
    rc_of_not _ (by rw [getLast?_append]; simp)]
  simp only [append_assoc]
  rw [r10_append _ _ (dyck_sep hu _), r10_append _ _ (dyck_sep hu _)]
  simp only [r10_tf, r10_f, r10_falses_append, cons_append, nil_append]
  induction c with
  | zero => simp
  | succ c ih => simpa [replicate_succ] using congrArg (false :: ·) ih
theorem part9 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (h : Rel 9 false p x y) : psiX y = psiX x := by
  obtain ⟨r, u, c, e, hx, hy⟩ := h
  have hxb := congrArg readBits hx.2.2.1
  have hyb := congrArg readBits hy
  have hr (z : Finset (Fin n)) : readBits ((sym z).rotate r) = (word z).rotate r :=
    sym_word_rotate z r
  simp only [hr, readBits_append, readBits_dk, readBits_cons, readBits_nil, readBits_F,
    replicate_succ, replicate_zero, decide_true, decide_false] at hxb
  simp only [hr, img9, readBits_append, readBits_dk, readBits_cons, readBits_nil, readBits_F,
    decide_true, decide_false] at hyb
  have h0 : ((word y).rotate r).count true = ((word x).rotate r).count true := by
    rw [hxb, hyb]
    simp [count_append, count_cons, count_replicate]
  have h1 : rc ((word y).rotate r) = rc ((word x).rotate r) := by
    rw [hxb, hyb]
    exact (rc_rule9 u hx.2.1.1 c e).symm
  exact psi_eq_of_Q_eq _ _ (by simp [word]) fun s => (Q_isRotated s (IsRotated.forall _ r)).symm.trans
    ((Q_eq_of_rc_eq _ _ h0 h1 s).trans (Q_isRotated s (IsRotated.forall _ r)))
@[simp] theorem dyck_nil : IsDyck [] := by simp [IsDyck]
theorem dyck_hill (u : List Bool) (hu : IsDyck u) : IsDyck (true :: (u ++ [false])) := by
  refine ⟨by simp [ht_append, hu.1], ?_⟩
  intro i
  cases i with
  | zero => simp
  | succ i =>
    simp only [take_succ_cons, ht_cons, if_true]
    by_cases hi : i ≤ u.length
    · rw [take_append_of_le_length hi]
      have := hu.2 i
      omega
    · rw [take_of_length_le (by simp; omega)]
      simp [ht_append, hu.1]
@[simp] theorem xU_append (A B : List (List Bool)) : xU (A ++ B) = xU A ++ xU B := by
  simp [xU]
@[simp] theorem xU_empties (m : ℕ) : xU (replicate m []) = replicate m false := by
  induction m <;> simp_all [replicate_succ, xU_cons, xU]
@[simp] theorem bq_empty (s : ℕ) : bq s [] = 0 := by simp [bq, MMN.iterate_r10_nil]
theorem Q_two_blocks (s : ℕ) (u w : List Bool) (hu : IsDyck u) (hw : IsDyck w) (m : ℕ) : Q s (u ++ [false] ++ w ++ replicate m false ++ [false]) =
      bq s u + bq s w := by
  have hr := Q_isRotated s (isRotated_append (l := u ++ [false] ++ w ++
    replicate m false) (l' := [false]))
  rw [hr]
  have he : [false] ++ (u ++ [false] ++ w ++ replicate m false) =
      xU ([u, w] ++ replicate m []) := by
    simp [xU_cons, xU, append_assoc]
  rw [he, Q_xU s _ (by simp) (by simp [*])]
  simp [bq, map_replicate, MMN.iterate_r10_nil]
theorem Q_one_block (s : ℕ) (u : List Bool) (hu : IsDyck u) (m : ℕ) : Q s (u ++ replicate (m + 1) false) = bq s u := by
  have hr := Q_isRotated s (isRotated_append (l := u) (l' := replicate (m + 1) false))
  rw [hr]
  have he : replicate (m + 1) false ++ u = xU (replicate m [] ++ [u]) := by
    rw [xU_append, xU_empties]
    simp [xU, replicate_succ', append_assoc]
  rw [he, Q_xU s _ (by simp) (by simp [or_imp, forall_and, *])]
  simp [bq, map_replicate, MMN.iterate_r10_nil]
theorem iterate_at_height (u : List Bool) (hu : IsDyck u) : r10^[hgt u] u = [] := by
  by_contra h
  have := (hillOn_iff u hu (hgt u + 1)).mp (Or.inr (by simpa using h))
  omega
theorem height_pos (u : List Bool) (hu : Dp u) : 0 < hgt u := by
  have := iterate_at_height u hu.1
  have := hu.2
  by_contra h
  simp_all [show hgt u = 0 by omega]
theorem bq_zero_of_height_le (u : List Bool) (hu : IsDyck u) (s : ℕ) (hs : hgt u ≤ s) : bq s u = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm]
  simp [bq, Function.iterate_add_apply, iterate_at_height u hu, MMN.iterate_r10_nil]
theorem psi_perm {a b : List ℕ} (h : a.Perm b) : psi a = psi b := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
    (pairwise_mergeSort' _ _) (pairwise_mergeSort' _ _)
  exact (mergeSort_perm _ _).trans (h.trans (mergeSort_perm _ _).symm)
theorem asc_eq_reverse {V : List ℕ} (hV : V.Pairwise (· ≥ ·)) : asc V = V.reverse := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (pairwise_mergeSort' _ _)
  · simpa only [pairwise_reverse] using hV
  · exact (mergeSort_perm _ _).trans (reverse_perm V).symm
@[simp] theorem Vl_length (a : List Bool) : (Vl a).length = gap a 0 := by simp [Vl]
theorem asc_vv (hx : 2 * x.card < n) (j : ℕ) (hj : j < nuV x) : (asc (Vl (word x))).getD j 0 = vv x (j + 1) := by
  obtain ⟨he, hv⟩ := isPart_psiX x hx
  rw [he] at hv
  rw [asc_eq_reverse hv.1, getD_reverse j (by simpa [nuV] using hj)]
  simp only [Vl_length, vv, nuV, Nat.sub_sub]
  congr 1 <;> omega
theorem Vl_positive (hx : 2 * x.card < n) : ∀ a ∈ Vl (word x), 0 < a := (isPart_psiX x hx).1 ▸ (isPart_psiX x hx).2.2.1
theorem Vl_sum (hx : 2 * x.card < n) : (Vl (word x)).sum = x.card := (isPart_psiX x hx).1 ▸ (isPart_psiX x hx).2.2.2
theorem asc_mem (V : List ℕ) (v : ℕ) : v ∈ asc V ↔ v ∈ V := by simp [asc]
theorem asc3 (hx : 2 * x.card < n) (hv : V23 x) : ∃ cs, asc (Vl (word x)) = vv x 1 :: vv x 2 :: vv x 3 :: cs ∧ vv x 1 ≤ vv x 2 ∧ ∀ d ∈ cs, vv x 3 ≤ d := by
  have hn := hv.1
  have hlen : (asc (Vl (word x))).length = nuV x := by simp [asc, nuV]
  have h1 := asc_vv x hx 0 (by omega)
  have h2 := asc_vv x hx 1 (by omega)
  have h3 := asc_vv x hx 2 (by omega)
  have hp : (asc (Vl (word x))).Pairwise (· ≤ ·) := pairwise_mergeSort' _ _
  rcases he : asc (Vl (word x)) with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> rw [he] at hlen h1 h2 h3 hp
  · simp at hlen; omega
  · simp at hlen; omega
  · simp at hlen; omega
  · simp only [getD_cons_succ, getD_cons_zero] at h1 h2 h3
    subst h1 h2 h3
    simp only [pairwise_cons, mem_cons] at hp
    exact ⟨cs, rfl, hp.1 _ (Or.inl rfl), hp.2.2.1⟩
theorem vv2_pos (hx : 2 * x.card < n) (hv : V23 x) : 0 < vv x 2 := by
  obtain ⟨cs, he, -⟩ := asc3 x hx hv
  exact Vl_positive x hx _ ((asc_mem _ _).mp (by rw [he]; simp))
theorem vmove (hx : 2 * x.card < n) (hy : 2 * y.card < n) (a b : ℕ) (hab : a ≠ b) (hQ : ∀ s, Q s (word y) + (if s ≤ a then 1 else 0) =
      Q s (word x) + (if s ≤ b then 1 else 0)) :
    a + 1 ∈ Vl (word x) ∧ (b = 0 ∨ b ∈ (Vl (word x)).erase (a + 1)) ∧
      psiX y = psi (mv (Vl (word x)) a b) :=
  let ⟨h1, h2, h3⟩ := Vl_move _ _ a b hab (by simp [word]) (gap_antitone x hx) (gap_antitone y hy) hQ
  ⟨h1, h2, psi_perm h3⟩
theorem Vl_le_of_Q_zero (a : List Bool) (b : ℕ) (hb : ∀ s, b ≤ s → Q s a = 0) : ∀ v ∈ Vl a, v ≤ b := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
  have hsub : (range a.length).filter (fun s => decide (i < gap a s)) ⊆ range b := by
    intro s hs
    simp only [mem_filter, decide_eq_true_eq, mem_range] at hs ⊢
    by_contra h
    simp [gap, hb s (by omega)] at hs
  simpa using (subperm_of_subset ((nodup_range (n := a.length)).filter _) hsub).length_le
theorem part_from_one (hx : 2 * x.card < n) (hy : 2 * y.card < n) (hc : y.card = x.card) (b : ℕ) (hb : 0 < b) (hQ : ∀ s, Q s (word y) + (if s ≤ 0 then 1 else 0) =
      Q s (word x) + (if s ≤ b then 1 else 0))
    (hbound : ∀ a ∈ Vl (word x), a ≤ b) :
    PLT (psiX x) (psiX y) ∧ (V23 x → Gap2 x.card (psiX x) (psiX y)) := by
  obtain ⟨ha, hb', hp⟩ := vmove x y hx hy 0 b (by omega) hQ
  have hrec : b ∈ (Vl (word x)).erase 1 := hb'.resolve_left (by omega)
  rw [hp]
  refine ⟨part_i _ (Vl_positive x hx) 0 b ha hrec (by omega), fun hv => ?_⟩
  obtain ⟨cs, he, -⟩ := asc3 x hx hv
  have := vv2_pos x hx hv
  simpa only [Vl_sum x hx, psiX] using part_ii _ (Vl_positive x hx) 0 b ha hrec (by simpa [nuV] using hv.1)
    (by simpa [he] using hv.2) (by simp [he]; omega) (by simpa [he] using hbound _ ((asc_mem _ _).mp (by simp [he])))
theorem predecessor_of_counts (hx : 2 * x.card < n) (hy : 2 * y.card < n) (hnu : 1 ≤ nuV x) (a : ℕ) (ha : a = vv x 1) (ha2 : 2 ≤ a) (hQ : ∀ s, Q s (word y) + (if s ≤ a - 1 then 1 else 0) =
      Q s (word x) + (if s ≤ 0 then 1 else 0)) :
    Succ x.card (psiX y) (psiX x) := by
  have hmin : (asc (Vl (word x))).getD 0 0 = a := by rw [asc_vv x hx 0 (by omega), ha]
  rw [(vmove x y hx hy (a - 1) 0 (by omega) hQ).2.2]
  simpa only [Vl_sum x hx, hmin, psiX] using part_iii _ (Vl_positive x hx) (by omega)
theorem unchanged_of_counts (a : ℕ) (hQ : ∀ s, Q s (word y) + (if s ≤ a then 1 else 0) =
      Q s (word x) + (if s ≤ a then 1 else 0)) : psiX y = psiX x := by
  exact psi_eq_of_Q_eq _ _ (by simp [word]) fun s => Nat.add_right_cancel (hQ s)
theorem increase_of_counts (hx : 2 * x.card < n) (hy : 2 * y.card < n) (a b : ℕ) (hab : a + 1 ≤ b) (hQ : ∀ s, Q s (word y) + (if s ≤ a then 1 else 0) =
      Q s (word x) + (if s ≤ b then 1 else 0)) : PLT (psiX x) (psiX y) := by
  obtain ⟨ha, hb, hp⟩ := vmove x y hx hy a b (by omega) hQ
  rw [hp]
  exact part_i _ (Vl_positive x hx) a b ha (hb.resolve_left (by omega)) hab
theorem gap_of_counts (hx : 2 * x.card < n) (hy : 2 * y.card < n) (hv : V23 x) (a b : ℕ) (ha : a + 1 ≤ vv x 2) (hb : vv x 3 ≤ b) (hQ : ∀ s, Q s (word y) + (if s ≤ a then 1 else 0) =
      Q s (word x) + (if s ≤ b then 1 else 0)) : Gap2 x.card (psiX x) (psiX y) := by
  have := hv.2
  obtain ⟨ha', hb', hp⟩ := vmove x y hx hy a b (by omega) hQ
  obtain ⟨cs, he, -⟩ := asc3 x hx hv
  rw [hp]
  simpa only [Vl_sum x hx, psiX] using part_ii _ (Vl_positive x hx) a b ha' (hb'.resolve_left (by omega))
    (by simpa [nuV] using hv.1) (by simpa [he] using hv.2) (by simpa [he] using ha) (by simpa [he] using hb)
@[simp] theorem bq_ten (s : ℕ) : bq s [true, false] = if s = 0 then 1 else 0 := by
  cases s <;> simp [bq, Function.iterate_succ_apply, MMN.iterate_r10_nil]
theorem Q_pat1 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool) (hx : pat1 p x r u) (s : ℕ) : Q s (word x) = bq s u + if s = 0 then 1 else 0 := by
  obtain ⟨k, hk⟩ : ∃ k, ell x = k + 2 := ⟨ell x - 2, by unfold ell; omega⟩
  have hxb := congrArg readBits hx.2.2.1
  have hr : readBits ((sym x).rotate r) = (word x).rotate r := sym_word_rotate x r
  simp only [hr, hk, readBits_append, readBits_dk, readBits_cons, readBits_nil, readBits_F, decide_true, decide_false] at hxb
  rw [← Q_isRotated s (IsRotated.forall (word x) r), hxb]
  simpa [replicate_succ'] using Q_two_blocks s u [true, false] hx.2.1.1 (dyck_hill [] dyck_nil) k
theorem Q_img1 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool) (hx : pat1 p x r u) (hy : (sym y).rotate r = img1 x u) (s : ℕ) : Q s (word y) = bq s u + if s ≤ hgt u then 1 else 0 := by
  obtain ⟨k, hk⟩ : ∃ k, ell x = k + 2 := ⟨ell x - 2, by unfold ell; omega⟩
  have hyb := congrArg readBits hy
  have hr : readBits ((sym y).rotate r) = (word y).rotate r := sym_word_rotate y r
  simp only [hr, img1, hk, readBits_append, readBits_dk, readBits_cons, readBits_nil, readBits_F, decide_true, decide_false] at hyb
  rw [← Q_isRotated s (IsRotated.forall (word y) r), hyb, Q_isRotated s (isRotated_append (l' := [true]))]
  simpa [bq_hill hx.2.1.1 s, hillOn_iff u hx.2.1.1 s, replicate_succ] using Q_one_block s _ (dyck_hill u hx.2.1.1) (k + 1)
theorem part1 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool) (hx : pat1 p x r u) (hy : (sym y).rotate r = img1 x u) : PLT (psiX x) (psiX y) ∧ (V23 x → Gap2 x.card (psiX x) (psiX y)) := by
  have hc := rule_card 1 false p x y hn ⟨r, u, hx, hy⟩
  have hb := height_pos u hx.2.1
  refine part_from_one x y (by omega) (by omega) hc (hgt u) hb (fun s => ?_) (Vl_le_of_Q_zero _ _ fun s hs => ?_)
  · rw [Q_pat1 p x hn r u hx s, Q_img1 p x y hn r u hx hy s]; simp only [Nat.le_zero]; omega
  · rw [Q_pat1 p x hn r u hx s, bq_zero_of_height_le u hx.2.1.1 s hs]; simp; omega
def symU (Ds : List (List Bool)) : List Sym :=
  (Ds.map fun D => .free :: dk D).flatten
def zeroBits (s : List Sym) : List Bool := s.map fun a => decide (a = .zero)
@[simp] theorem symU_nil : symU [] = [] := rfl
@[simp] theorem symU_cons (D : List Bool) (Ds : List (List Bool)) : symU (D :: Ds) = .free :: (dk D ++ symU Ds) := by simp [symU]
@[simp] theorem symU_append (A B : List (List Bool)) : symU (A ++ B) = symU A ++ symU B := by
  simp [symU]
@[simp] theorem readBits_symU (Ds : List (List Bool)) : readBits (symU Ds) = xU Ds := by
  induction Ds with
  | nil => rfl
  | cons D Ds ih => simp [xU_cons, ih]
@[simp] theorem zeroBits_dk (D : List Bool) : zeroBits (dk D) = D.map not := by
  simp only [zeroBits, dk, map_map]
  congr 1
  funext b; cases b <;> rfl
@[simp] theorem zeroBits_symU (Ds : List (List Bool)) : zeroBits (symU Ds) = fU Ds := by
  induction Ds with
  | nil => rfl
  | cons D Ds ih =>
    simp only [symU_cons, zeroBits, map_cons, map_append, decide_false]
    change false :: (zeroBits (dk D) ++ zeroBits (symU Ds)) = _
    rw [zeroBits_dk, ih]
    simp [fU]
theorem sym_eq_of_bits (a b : List Sym) (h1 : readBits a = readBits b) (h0 : zeroBits a = zeroBits b) : a = b := by
  induction a generalizing b with
  | nil => simpa [readBits] using h1.symm
  | cons a as ih =>
    cases b with
    | nil => simp at h1
    | cons b bs =>
      simp only [readBits_cons, zeroBits, map_cons, cons.injEq] at h1 h0
      rw [ih bs h1.2 h0.2]; cases a <;> cases b <;> simp_all
theorem zeroBits_sym (hx : 2 * x.card < n) : zeroBits (sym x) = word (fac x) := by
  have hd := disjoint_fac x hx
  simp only [zeroBits, sym, word, map_ofFn, Function.comp_def]
  congr 1; funext j; unfold symAt; split_ifs <;> simp_all [Finset.disjoint_left]
theorem sym_rotate (c : Fin n) : (sym x).rotate c.val = ofFn (fun j : Fin n => symAt x (c + j)) := by
  apply ext_getElem (by simp)
  intro k _ _
  simp only [getElem_rotate, sym, List.getElem_ofFn, length_ofFn]
  congr 1; ext; simp [Fin.val_add, Nat.add_comm]
theorem sym_cut_exists (hx : 2 * x.card < n) (c : Fin n) (hc : symAt x c = .free) : ∃ Ds, Ds ≠ [] ∧ (∀ D ∈ Ds, IsDyck D) ∧ (sym x).rotate c.val = symU Ds := by
  obtain ⟨hcx, hcf⟩ := (symAt_free x c).mp hc
  obtain ⟨Ds, hne, hD, h1, h0⟩ := cut_exists x hx c hcx hcf
  refine ⟨Ds, hne, hD, sym_eq_of_bits _ _ (by rw [readBits_symU, ← h1]; exact sym_word_rotate x c) ?_⟩
  rw [zeroBits, map_rotate, ← zeroBits, zeroBits_sym x hx, zeroBits_symU, h0]
theorem sym_cut_exists_nat (hx : 2 * x.card < n) (r : ℕ) (L : List Sym) (h : (sym x).rotate r = .free :: L) : ∃ Ds, Ds ≠ [] ∧ (∀ D ∈ Ds, IsDyck D) ∧ .free :: L = symU Ds := by
  have hr : (sym x).rotate (r : Fin n).val = (sym x).rotate r := by
    simpa only [Fin.val_natCast, sym_length] using rotate_mod (sym x) r
  have hh := congrArg (·[0]?) (hr.trans h)
  rw [sym_rotate] at hh
  obtain ⟨Ds, hn, hd, he⟩ := sym_cut_exists x hx (r : Fin n) (by simpa [List.getElem?_ofFn, Nat.pos_of_neZero n] using hh)
  exact ⟨Ds, hn, hd, h.symm.trans (hr.symm.trans he)⟩
def sh (L : List Sym) : ℤ :=
  (L.map fun a => match a with | .one => 1 | .zero => -1 | .free => 0).sum
@[simp] theorem sh_nil : sh [] = 0 := rfl
@[simp] theorem sh_cons (a : Sym) (L : List Sym) : sh (a :: L) = (match a with | .one => 1 | .zero => -1 | .free => 0) + sh L := by simp [sh]
@[simp] theorem sh_append (L R : List Sym) : sh (L ++ R) = sh L + sh R := by simp [sh]
@[simp] theorem sh_dk (D : List Bool) : sh (dk D) = ht D := by
  induction D with
  | nil => rfl
  | cons b D ih => cases b <;> simp [dk, ht_cons, ← ih]
structure Good (L : List Sym) : Prop where
  tot : sh L = 0
  nonneg : ∀ A B, L = A ++ B → 0 ≤ sh A
  sep : ∀ A B, L = A ++ .free :: B → sh A = 0
@[simp] theorem good_nil : Good [] := by constructor <;> simp
theorem free_not_mem_dk (D : List Bool) : .free ∉ dk D := by
  simp [dk]
theorem good_dk (D : List Bool) (hD : IsDyck D) : Good (dk D) := by
  refine ⟨by simpa using hD.1, ?_, ?_⟩
  · intro A B he
    have hh : A = dk (D.take A.length) := by
      have hh := congrArg (take A.length) he
      simpa [dk, ← map_take] using hh.symm
    rw [hh, sh_dk]
    exact hD.2 _
  · intro A B he
    exact False.elim (free_not_mem_dk D (by rw [he]; simp))
theorem good_split (A B : List Sym) (h : Good (A ++ B)) (hA : sh A = 0) : Good A ∧ Good B :=
  ⟨⟨hA, fun P S he => h.nonneg P (S ++ B) (by simp [he]), fun P S he => h.sep P (S ++ B) (by simp [he])⟩,
   ⟨by simpa [hA] using h.tot, fun P S he => by simpa [hA] using h.nonneg (A ++ P) S (by simp [he]),
    fun P S he => by simpa [hA] using h.sep (A ++ P) S (by simp [he])⟩⟩
theorem good_prefix (A B : List Sym) (h : Good (A ++ B)) (hB : sh B = 0) : Good A :=
  (good_split A B h (by simpa [hB] using h.tot)).1
theorem good_append (A B : List Sym) (ha : Good A) (hb : Good B) : Good (A ++ B) := by
  refine ⟨by simp [ha.tot, hb.tot], ?_, ?_⟩
  · intro P S he
    rcases append_eq_append_iff.mp he with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
    · rw [h1, sh_append, ha.tot, zero_add]
      exact hb.nonneg C S h2
    · exact ha.nonneg P C h1
  · intro P S he
    rcases append_eq_append_iff.mp he with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
    · rw [h1, sh_append, ha.tot, zero_add]
      exact hb.sep C S h2
    · cases C with
      | nil => simpa using (congrArg sh h1.symm).trans ha.tot
      | cons c C =>
        have hc : c = .free := by simpa using (congrArg head? h2).symm
        subst c
        exact ha.sep P C h1
@[simp] theorem good_free : Good [.free] := by
  refine ⟨rfl, fun A B he => ?_, fun A B he => ?_⟩ <;> rcases A with _ | ⟨a, _ | ⟨b, A⟩⟩ <;> simp_all <;> cases he.1 <;> simp
@[simp] theorem good_free_cons (L : List Sym) : Good (.free :: L) ↔ Good L :=
  ⟨fun h => (good_split [.free] L h rfl).2, good_append [.free] L good_free⟩
theorem good_symU (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) : Good (symU Ds) := by
  induction Ds <;> simp_all [good_append, good_dk]
def symPair (a : Sym) : Bool × Bool := (decide (a = .one), decide (a = .zero))
def pairSym (q : Bool × Bool) : Sym := if q.1 then .one else if q.2 then .zero else .free
@[simp] theorem pairSym_symPair (a : Sym) : pairSym (symPair a) = a := by cases a <;> rfl
@[simp] theorem decode_encode (L : List Sym) : (L.map symPair).map pairSym = L := by simp [Function.comp_def]
theorem sh_decode (L : List (Bool × Bool)) : sh (L.map pairSym) = hsum L := by
  induction L with
  | nil => rfl
  | cons q L ih => cases q with | mk a b => cases a <;> cases b <;> simp [pairSym, ih]
theorem good_cutOK (L : List Sym) (h : Good L) : CutOK (L.map symPair) := by
  constructor
  · intro q hq
    obtain ⟨a, _, rfl⟩ := mem_map.mp hq
    cases a <;> decide
  · intro P S he
    rw [← sh_decode]
    apply h.nonneg _ (S.map pairSym)
    simpa only [decode_encode, map_append] using congrArg (map pairSym) he
  · intro P S he
    rw [← sh_decode]
    apply h.sep _ (S.map pairSym)
    simpa only [decode_encode, map_append, map_cons, pairSym, Bool.false_eq_true, ↓reduceIte] using congrArg (map pairSym) he
  · rw [← sh_decode, decode_encode]
    exact h.tot
theorem good_blocks (L : List Sym) (h : Good L) : ∃ D Ds, IsDyck D ∧ (∀ E ∈ Ds, IsDyck E) ∧ L = dk D ++ symU Ds := by
  have hc := good_cutOK (.free :: L) ((good_free_cons _).mpr h)
  obtain ⟨Ds, hne, hd, h1, h0⟩ := cut_form ((.free :: L).map symPair) rfl hc
  have he : .free :: L = symU Ds := by
    apply sym_eq_of_bits
    · rw [readBits_symU]
      simpa only [map_map, Function.comp_def, symPair, readBits, zeroBits] using h1
    · rw [zeroBits_symU]
      simpa only [map_map, Function.comp_def, symPair, readBits, zeroBits] using h0
  obtain ⟨D, Ds, rfl⟩ := exists_cons_of_ne_nil hne
  refine ⟨D, Ds, hd D (by simp), fun E hE => hd E (by simp [hE]), ?_⟩
  simpa only [symU_cons, cons.injEq, true_and] using he
theorem good_tail (hx : 2 * x.card < n) (r : ℕ) (A t : List Sym) (hA : Good A) (h : (sym x).rotate r = A ++ .free :: t) : Good t := by
  have hc : (sym x).rotate (r + A.length) = .free :: (t ++ A) := by
    rw [← rotate_rotate, h, rotate_append_length_eq]
    rfl
  obtain ⟨Ds, _, hD, he⟩ := sym_cut_exists_nat x hx _ _ hc
  have hg : Good (.free :: (t ++ A)) := he ▸ good_symU Ds hD
  exact good_prefix t A ((good_free_cons _).mp hg) hA.tot
@[simp] theorem good_F (m : ℕ) : Good (F m) := by
  induction m <;> simp_all [F, replicate_succ]
theorem dk_append (D E : List Bool) : dk (D ++ E) = dk D ++ dk E := by simp [dk]
theorem dk_cons (b : Bool) (D : List Bool) : dk (b :: D) = (if b then .one else .zero) :: dk D := rfl
@[simp] theorem dk_nil : dk [] = [] := rfl
theorem dk_bb (a : ℕ) : dk (bb a) = O a ++ Z a := by simp [bb, dk, O, Z]
theorem bb_hill (a : ℕ) (ha : 1 ≤ a) : bb a = true :: (bb (a - 1) ++ [false]) := by
  cases a; omega; rw [bb, replicate_succ, replicate_succ']; simp [bb]
theorem dyck_bb (a : ℕ) : IsDyck (bb a) := by
  induction a with
  | zero => exact dyck_nil
  | succ a ih => rw [bb_hill _ (by omega)]; exact dyck_hill _ ih
def SQ (s : ℕ) (L : List Sym) : ℕ := bq s (readBits L)
@[simp] theorem iterate_false_cons (s : ℕ) (L : List Bool) : r10^[s] (false :: L) = false :: r10^[s] L := by
  induction s <;> simp_all [Function.iterate_succ_apply']
theorem iterate_dyck_append_any (s : ℕ) (D E : List Bool) (hD : IsDyck D) : r10^[s] (D ++ E) = r10^[s] D ++ r10^[s] E := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact r10_append _ _ (dyck_sep (hD.iterate_r10 s) _)
theorem iterate_xU_append_any (s : ℕ) (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (E : List Bool) : r10^[s] (xU Ds ++ E) = r10^[s] (xU Ds) ++ r10^[s] E := by
  induction Ds with
  | nil => simp [xU, MMN.iterate_r10_nil]
  | cons D Ds ih =>
    simp only [xU_cons, cons_append, iterate_false_cons, append_assoc]
    rw [iterate_dyck_append_any s D _ (hD D (by simp)),
      iterate_dyck_append_any s D _ (hD D (by simp)), ih (fun F hF => hD F (by simp [hF]))]
    simp [append_assoc]
theorem bq_xU (s : ℕ) (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) : bq s (xU Ds) = (Ds.map (bq s)).sum := by
  induction Ds with
  | nil => simp [xU]
  | cons D Ds ih =>
    simp only [xU_cons, bq, iterate_false_cons,
      iterate_dyck_append_any s D _ (hD D (by simp)), count_cons, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero, count_append, map_cons, sum_cons]
    exact congrArg ((bq s D) + ·) (ih (fun F hF => hD F (by simp [hF])))
theorem SQ_append (s : ℕ) (A B : List Sym) (hA : Good A) : SQ s (A ++ B) = SQ s A + SQ s B := by
  obtain ⟨D, Ds, hd, hds, rfl⟩ := good_blocks A hA
  simp only [SQ, readBits_append, readBits_dk, readBits_symU, bq, append_assoc]
  rw [iterate_dyck_append_any s D _ hd, iterate_dyck_append_any s D _ hd,
    iterate_xU_append_any s Ds hds]
  simp [count_append, Nat.add_assoc]
@[simp] theorem SQ_nil (s : ℕ) : SQ s [] = 0 := by simp [SQ]
@[simp] theorem SQ_dk (s : ℕ) (D : List Bool) : SQ s (dk D) = bq s D := by simp [SQ]
@[simp] theorem SQ_free_cons (s : ℕ) (L : List Sym) : SQ s (.free :: L) = SQ s L := by
  simp [SQ, bq, iterate_false_cons]
@[simp] theorem SQ_F (s m : ℕ) : SQ s (F m) = 0 := by
  induction m <;> simp_all [F, replicate_succ]
theorem Q_good_free (s : ℕ) (A B : List Sym) (hA : Good A) (hB : Good B) : Q s (readBits (A ++ .free :: B)) = SQ s A + SQ s B := by
  have hr : Q s (readBits (A ++ .free :: B)) = Q s (false :: readBits (B ++ A)) := by
    simpa only [readBits_append, readBits_cons, show decide (Sym.free = Sym.one) = false from rfl, cons_append]
      using Q_isRotated s (isRotated_append (l := readBits A) (l' := false :: readBits B))
  rw [hr]
  obtain ⟨D, Ds, hd, hds, he⟩ := good_blocks (B ++ A) (good_append B A hB hA)
  have hb : false :: readBits (B ++ A) = xU (D :: Ds) := by
    rw [he]; simp [xU_cons]
  rw [hb, Q_xU s _ (by simp) (by simpa using And.intro hd hds)]
  have heq : SQ s (B ++ A) = bq s D + (Ds.map (bq s)).sum := by
    rw [he, SQ_append _ _ _ (good_dk D hd)]
    rw [SQ_dk]
    change bq s D + bq s (readBits (symU Ds)) = _
    rw [readBits_symU, bq_xU s Ds hds]
  rw [SQ_append s B A hB] at heq
  change bq s D + (Ds.map (bq s)).sum = _
  omega
theorem Q_good (s : ℕ) (L : List Sym) (h : Good L) (hf : .free ∈ L) : Q s (readBits L) = SQ s L := by
  obtain ⟨A, B, he⟩ := mem_iff_append.mp hf
  subst L
  have ha : sh A = 0 := h.sep A B rfl
  obtain ⟨hA, hB⟩ := good_split A (.free :: B) h ha
  rw [Q_good_free s A B hA ((good_free_cons _).mp hB), SQ_append s A _ hA, SQ_free_cons]
theorem Q_of_symbols (r : ℕ) (L : List Sym) (he : (sym x).rotate r = L) (hg : Good L) (hf : .free ∈ L) (s : ℕ) : Q s (word x) = SQ s L := by
  rw [← Q_isRotated s (List.IsRotated.forall _ r), ← sym_word_rotate, he]
  exact Q_good s L hg hf
@[simp] theorem bb_eq_nil (a : ℕ) : bb a = [] ↔ a = 0 := by simp [bb]
@[simp] theorem r10_bb (a : ℕ) : r10 (bb a) = bb (a - 1) := by
  induction a with
  | zero => simp [bb]
  | succ a ih =>
    rw [bb_hill (a + 1) (by omega)]
    simp only [Nat.add_sub_cancel]
    by_cases ha : a = 0
    · subst a; simp [bb]
    · rw [MMN.r10_hill (dyck_bb a) (by simpa using ha), ih]
      simpa using (bb_hill a (by omega)).symm
@[simp] theorem iterate_bb (s a : ℕ) : r10^[s] (bb a) = bb (a - s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, r10_bb]
    congr 1
@[simp] theorem height_bb (a : ℕ) : hgt (bb a) = a := by
  have he (s : ℕ) : s ≤ hgt (bb a) ↔ s ≤ a := by
    rw [← hillOn_iff _ (dyck_bb a), hillOn, iterate_bb, ne_eq, bb_eq_nil]
    omega
  exact Nat.le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)
@[simp] theorem bq_bb (s a : ℕ) : bq s (bb a) = a - s := by
  rw [bq, iterate_bb]
  simp [bb, count_replicate]
@[simp] theorem good_var3 (v : Bool) : Good (var3 v) := by
  have hd := good_dk [true, false] (dyck_hill [] dyck_nil)
  cases v
  · simpa [var3, dk] using good_append _ _ hd good_free
  · simpa [var3, dk] using good_append _ _ good_free hd
section
@[local simp] private theorem ls1 : type_of% @good_append := @good_append
@[local simp] private theorem ls2 : type_of% @good_dk := @good_dk
@[local simp] private theorem ls3 : type_of% @dyck_bb := @dyck_bb
@[local simp] private theorem ls4 : type_of% @dyck_hill := @dyck_hill
@[local simp] private theorem ls5 : type_of% @dyck_append := @dyck_append
@[simp] theorem SQ_var3 (s : ℕ) (v : Bool) : SQ s (var3 v) = if s = 0 then 1 else 0 := by
  have he : var3 false = dk (bb 1) ++ [.free] := rfl
  cases v
  · rw [he, SQ_append _ _ _ (by simp)]
    simp [bq_bb]; split_ifs <;> omega
  · change SQ s (.free :: dk (bb 1)) = _
    simp [bq_bb]; split_ifs <;> omega
theorem dk_bb_pos (a : ℕ) (ha : 1 ≤ a) : dk (bb a) = [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] := by
  rw [bb_hill a ha]
  simp [dk_append, dk_cons, dk_bb, append_assoc]
theorem Q_mountain_split (hx : 2 * x.card < n) (r a : ℕ) (t : List Sym) (v : Bool) (ha : 1 ≤ a) (hs : (sym x).rotate r = dk (bb a) ++ [.free, .free, .free] ++ t) (hi : (sym y).rotate r = [.free] ++ dk (bb (a - 1)) ++ [.free] ++ var3 v ++ t) : ∀ s, Q s (word y) + (if s ≤ a - 1 then 1 else 0) =
      Q s (word x) + (if s ≤ 0 then 1 else 0) := by
  have ht : Good t := by simpa using good_tail x hx r (dk (bb a)) (.free :: .free :: t) (by simp) (by simpa using hs)
  intro s
  rw [Q_of_symbols y r _ hi (by simp (maxDischargeDepth := 9) [*]) (by simp) s,
    Q_of_symbols x r _ hs (by simp (maxDischargeDepth := 9) [*]) (by simp) s]
  simp (maxDischargeDepth := 9) [SQ_append, *, bq_bb]
  split_ifs <;> omega
theorem part2 (v : Bool) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r a : ℕ) (t : List Sym) (hx : pat2 p x r a t) (hy : (sym y).rotate r = img2 v a t) : Succ x.card (psiX y) (psiX x) := by
  have hc := rule_card 2 v p x y hn ⟨r, a, t, hx, hy⟩
  obtain ⟨hr, ha, hs, hh, hnV, hav, heven⟩ := hx
  exact predecessor_of_counts x y (by omega) (by omega) (by omega) a hav (by omega)
    (Q_mountain_split x y (by omega) r a t v ha (by simpa [dk_bb_pos a ha, F, replicate_succ] using hs)
      (by simpa [img2, dk_bb] using hy))
theorem part4 (v : Bool) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r a c : ℕ) (t : List Sym) (hx : pat4 p x r a c t) (hy : (sym y).rotate r = img4 v a c t) : (3 ≤ a → Succ x.card (psiX y) (psiX x)) ∧ (a = 1 → psiX y = psiX x) := by
  have hc := rule_card 4 v p x y hn ⟨r, a, c, t, hx, hy⟩
  obtain ⟨hr, ha, hs, hh, hnV, hav, hodd, hlast⟩ := hx
  have hQ := Q_mountain_split x y (by omega) r a (F c ++ t) v ha
    (by simpa [dk_bb_pos a ha, F, replicate_succ] using hs) (by simpa [img4, dk_bb] using hy)
  exact ⟨fun _ => predecessor_of_counts x y (by omega) (by omega) (by omega) a hav (by omega) hQ,
    fun ha1 => unchanged_of_counts x y 0 (by simpa [ha1] using hQ)⟩
theorem dyck_boundary_length (D E A B : List Bool) (hD : ht D = 0) (hE : IsDyck E) (h : D ++ false :: A = E ++ B) : E.length ≤ D.length := by
  by_contra hle
  have hn : D.length + 1 ≤ E.length := by omega
  have hh := congrArg (take (D.length + 1)) h
  rw [take_append_of_le_length hn] at hh
  have hd : (D ++ false :: A).take (D.length + 1) = D ++ [false] := by
    simp [take_append]
  rw [hd] at hh
  have hp := hE.2 (D.length + 1)
  rw [← hh, ht_append, hD] at hp
  simp at hp
theorem xU_injective_dyck (Ds Es : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (hE : ∀ E ∈ Es, IsDyck E) (h : xU Ds = xU Es) : Ds = Es := by
  have hl : Ds.length = Es.length := by
    have hh := congrArg ht h
    rw [ht_xU Ds hD, ht_xU Es hE] at hh
    omega
  induction Ds generalizing Es with
  | nil => exact (length_eq_zero_iff.mp (by simpa using hl.symm)).symm
  | cons D Ds ih =>
    cases Es with
    | nil => simp at hl
    | cons E Es =>
      have hd := hD D (by simp)
      have he := hE E (by simp)
      have hds : ∀ F ∈ Ds, IsDyck F := fun F hF => hD F (by simp [hF])
      have hes : ∀ F ∈ Es, IsDyck F := fun F hF => hE F (by simp [hF])
      have heq : D ++ xU Ds = E ++ xU Es := by simpa only [xU_cons, cons.injEq, true_and] using h
      have hde : D = E := by
        cases Ds with
        | nil =>
          have : Es = [] := length_eq_zero_iff.mp (by simpa using hl.symm)
          simpa [this, xU] using heq
        | cons D' Ds =>
          cases Es with
          | nil => simp at hl
          | cons E' Es =>
            have hl1 := dyck_boundary_length D E (D' ++ xU Ds) (xU (E' :: Es)) hd.1 he heq
            have hl2 := dyck_boundary_length E D (E' ++ xU Es) (xU (D' :: Ds)) he.1 hd heq.symm
            have hlen : D.length = E.length := by omega
            have hh := congrArg (take D.length) heq
            simpa [hlen] using hh
      subst E
      have hrest := append_cancel_left heq
      exact congrArg (D :: ·) (ih Es hds hes hrest (by simpa using hl))
theorem sym_of_cut (hy : 2 * y.card < n) (c : Fin n) (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D) (h : (word y).rotate c.val = xU Ds) : (sym y).rotate c.val = symU Ds := by
  obtain ⟨hc1, hc0⟩ := unmatched_of_cut y hy c Ds hne hD h
  obtain ⟨Es, _, hE, h1, h0⟩ := cut_exists y hy c hc1 hc0
  have he : Es = Ds := xU_injective_dyck Es Ds hE hD (h1.symm.trans h)
  subst Es
  apply sym_eq_of_bits
  · rw [readBits_symU]
    exact (sym_word_rotate y c.val).trans h
  · rw [show zeroBits ((sym y).rotate c.val) = (zeroBits (sym y)).rotate c.val from
      map_rotate _ _ _, zeroBits_sym y hy, zeroBits_symU]
    exact h0
@[simp] theorem count_readBits (L : List Sym) : (readBits L).count true = ones L := by
  induction L with
  | nil => rfl
  | cons a L ih => cases a <;> simp [ih, Nat.add_comm]
@[simp] theorem count_word : (word x).count true = x.card := by
  rw [← sym_word x]
  exact (count_readBits (sym x)).trans (ones_sym x)
theorem ht_count (L : List Bool) : ht L = 2 * (L.count true : ℤ) - L.length := by
  induction L with
  | nil => simp
  | cons b L ih => cases b <;> simp [ih] <;> omega
theorem sparse_of_cut (r : ℕ) (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D) (h : (word y).rotate r = xU Ds) : 2 * y.card < n := by
  have hh := congrArg ht h
  rw [ht_count, ht_xU Ds hD] at hh
  have hc : ((word y).rotate r).count true = y.card := by
    exact (rotate_perm (word y) r).count_eq true |>.trans (count_word y)
  have hl : ((word y).rotate r).length = n := by simp [word]
  rw [hc, hl] at hh
  have hp : 0 < Ds.length := length_pos_iff.mpr hne
  omega
theorem sym_of_cut_nat (r : ℕ) (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D) (h : (word y).rotate r = xU Ds) : (sym y).rotate r = symU Ds := by
  have hrw : (word y).rotate (r : Fin n).val = (word y).rotate r := by
    simpa only [Fin.val_natCast, word, length_ofFn] using rotate_mod (word y) r
  have hrs : (sym y).rotate (r : Fin n).val = (sym y).rotate r := by
    simpa only [Fin.val_natCast, sym_length] using rotate_mod (sym y) r
  rw [← hrs]
  exact sym_of_cut y (sparse_of_cut y r Ds hne hD h) (r : Fin n) Ds hne hD (hrw.trans h)
theorem exists_word (L : List Bool) (hl : L.length = n) : ∃ y : Finset (Fin n), word y = L := by
  classical
  let y : Finset (Fin n) := Finset.univ.filter fun j => L[j.val]'(by omega) = true
  refine ⟨y, ?_⟩
  apply ext_getElem (by simp [word, hl])
  intro j hj hj'
  simp only [word, List.getElem_ofFn, y, Finset.mem_filter, Finset.mem_univ, true_and]
  simp
theorem exists_word_rotate (L : List Bool) (hl : L.length = n) (r : ℕ) : ∃ y : Finset (Fin n), (word y).rotate r = L := by
  obtain ⟨y, hy⟩ := exists_word (L.rotate (n - r % n)) (by simpa using hl)
  refine ⟨y, ?_⟩
  rw [hy, ← rotate_mod _ r]
  simp only [length_rotate, hl]
  rw [rotate_rotate, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_neZero n)))]
  simpa only [← hl] using rotate_length L
theorem exists_sym_rotate_cut (L : List Sym) (hl : L.length = n) (r c : ℕ) (t : List Sym) (he : L.rotate c = .free :: t) (ht : Good t) : ∃ y : Finset (Fin n), (sym y).rotate r = L := by
  obtain ⟨y, hy⟩ := exists_word_rotate (readBits L) (by simpa [readBits] using hl) r
  obtain ⟨D, Ds, hd, hds, htD⟩ := good_blocks t ht
  have hcut : (word y).rotate (r + c) = xU (D :: Ds) := by
    rw [← rotate_rotate, hy]
    change ((L.map fun a => decide (a = .one)).rotate c) = _
    rw [← map_rotate, he]
    change readBits (.free :: t) = _
    rw [readBits_cons, htD]
    simp [xU_cons]
  have hs := sym_of_cut_nat y (r + c) (D :: Ds) (by simp) (by simpa using And.intro hd hds) hcut
  refine ⟨y, rotate_injective c ?_⟩
  dsimp only
  rw [rotate_rotate, hs, he, htD, symU_cons]
theorem exists_sym_rotate_good (L : List Sym) (hl : L.length = n) (r : ℕ) (hg : Good L) (hf : .free ∈ L) : ∃ y : Finset (Fin n), (sym y).rotate r = L := by
  obtain ⟨A, B, he⟩ := mem_iff_append.mp hf
  subst L
  have hA := hg.sep A B rfl
  obtain ⟨hga, hgb⟩ := good_split A (.free :: B) hg hA
  exact exists_sym_rotate_cut _ hl r A.length (B ++ A)
    (by rw [rotate_append_length_eq]; rfl)
    (good_append B A ((good_free_cons _).mp hgb) hga)
@[local simp] private theorem g10 (X : List Sym) (h : Good X) : Good (.one :: .zero :: X) :=
  good_append [.one, .zero] X (good_dk [true, false] (dyck_hill [] dyck_nil)) h
@[local simp] private theorem vlen (v : Bool) : (var3 v).length = 3 := by cases v <;> rfl
private theorem exists_image1 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool) (hx : pat1 p x r u) : ∃ y : Finset (Fin n), (sym y).rotate r = img1 x u := by
  have hh := congrArg length hx.2.2.1
  simp [dk, F] at hh
  apply exists_sym_rotate_cut _ (by simp [dk, F, img1]; unfold ell at *; omega) r (dk u ++ [Sym.zero]).length
    ([.free] ++ F (ell x - 2) ++ dk (true :: (u ++ [false])))
  · rw [show img1 x u = (dk u ++ [.zero]) ++ .free :: ([.free] ++ F (ell x - 2) ++ [.one]) by simp [img1],
      rotate_append_length_eq]
    simp [dk_append, dk_cons]
  · simp (maxDischargeDepth := 20) [hx.2.1.1]
private theorem exists_image24 (hn : 2 * x.card < n) (r a : ℕ) (t : List Sym) (v : Bool) (ha : 1 ≤ a) (hs : (sym x).rotate r = dk (bb a) ++ [.free, .free, .free] ++ t) : ∃ y : Finset (Fin n), (sym y).rotate r = [.free] ++ dk (bb (a - 1)) ++ [.free] ++ var3 v ++ t := by
  have := congrArg length hs
  have : Good t := by simpa using good_tail x hn r (dk (bb a)) (.free :: .free :: t) (by simp) (by simpa using hs)
  apply exists_sym_rotate_good _ (by simp [dk, bb] at *; omega) <;> simp [*]
private theorem exists_image35 (hn : 2 * x.card < n) (r a c : ℕ) (u w : List Bool) (t : List Sym) (ha : 1 ≤ a) (hu : IsDyck u) (hw : IsDyck w) (hs : (sym x).rotate r = dk u ++ dk (bb a) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t) : ∃ y : Finset (Fin n), (sym y).rotate r = dk u ++ [.free] ++ dk (bb (a - 1)) ++ [.free] ++ F c ++
      dk (true :: (w ++ [false])) ++ t := by
  have := congrArg length hs
  have : Good t := good_tail x hn r (dk u ++ dk (bb a) ++ F c ++ [.free] ++ dk w) t
    (by simp (maxDischargeDepth := 20) [*]) (by simpa using hs)
  apply exists_sym_rotate_good _ (by simp [dk, bb, F] at *; omega) <;> simp (maxDischargeDepth := 20) [*]
private theorem exists_image6 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r b : ℕ) (w : List Bool) (t : List Sym) (hx : pat6 p x r b w t) : ∃ y : Finset (Fin n), (sym y).rotate r = img6 b w t := by
  obtain ⟨hr, hb, hs, hp, hw, htf, hv, hbv⟩ := hx
  have := congrArg length hs
  have : Good t := good_tail x (by omega) r (dk (bb b) ++ [.one, .zero] ++ [.free] ++ dk w) t
    (by simp (maxDischargeDepth := 20) [hw.1]) (by simpa [dk_bb_pos b hb] using hs)
  rw [show img6 b w t = [.free] ++ dk (bb (b - 1)) ++ [.free] ++
      dk ([true, false] ++ (true :: (w ++ [false]))) ++ t by simp [dk_append, dk_cons, img6, dk_bb]]
  have h6 := dyck_append (dyck_hill [] dyck_nil) (dyck_hill _ hw.1)
  simp at h6
  apply exists_sym_rotate_good _ (by simp [dk, bb, O, Z] at *; omega) <;> simp (maxDischargeDepth := 20) [hw.1, *]
private theorem exists_image7 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r c b e : ℕ) (w : List Bool) (t : List Sym) (hx : pat7 p x r c b e w t) : ∃ y : Finset (Fin n), (sym y).rotate r = img7 c b e w t := by
  obtain ⟨hr, hs, hp, hw, hv, hb, hbc⟩ := hx
  have := congrArg length hs
  have : Good t := good_tail x (by omega) r
      ([.one, .zero] ++ F c ++ [.free] ++ dk (bb b) ++ F e ++ [.free] ++ dk w) t
    (by simp (maxDischargeDepth := 20) [hw.1]) (by simpa [dk_bb] using hs)
  rw [show img7 c b e w t = [.free, .free] ++ F c ++ [.free] ++ dk (bb b) ++ F e ++
      dk (true :: (w ++ [false])) ++ t by simp [dk_append, dk_cons, img7, dk_bb]]
  apply exists_sym_rotate_good _ (by simp [dk, bb, O, Z, F] at *; omega) <;> simp (maxDischargeDepth := 20) [hw.1, *]
private theorem exists_image8 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool) (c b e : ℕ) (hx : pat8 p x r u c b e) : ∃ y : Finset (Fin n), (sym y).rotate r = img8 u c b e := by
  obtain ⟨hr, hu, hb, hs, hp, hv, hbv, hbc⟩ := hx
  have := congrArg length hs
  apply exists_sym_rotate_cut _ (by simp [dk, O, Z, F, img8] at *; omega) r (dk u ++ [Sym.one, .zero, .zero] ++ F c).length
    (dk (bb (b - 1)) ++ [.free] ++ F e ++ dk (true :: ((u ++ [true, false]) ++ [false])) ++ F c)
  · rw [show img8 u c b e = (dk u ++ [.one, .zero, .zero] ++ F c) ++ .free :: (dk (bb (b - 1)) ++ [.free] ++ F e ++ [.one])
      by simp [img8, dk_bb], rotate_append_length_eq]
    simp [dk_append, dk_cons]
  · have h8 := dyck_hill _ (dyck_append hu.1 (dyck_hill [] dyck_nil))
    simp at h8
    simp (maxDischargeDepth := 20) [h8]
private theorem exists_image9 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool) (c e : ℕ) (hx : pat9 p x r u c e) : ∃ y : Finset (Fin n), (sym y).rotate r = img9 u c e := by
  obtain ⟨hr, hu, hs, hp, hv, h3⟩ := hx
  have := congrArg length hs
  apply exists_sym_rotate_good _ (by simp [dk, F, img9] at *; omega) <;> simp (maxDischargeDepth := 20) [img9, hu.1]
theorem rule_exists (i : ℕ) (v : Bool) (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (hx : Pat i p x) : ∃ y, Rel i v p x y := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp only [Pat, Rel] at hx ⊢
  · obtain ⟨r, u, hx⟩ := hx
    exact (exists_image1 p x hn r u hx).imp fun y hy => ⟨r, u, hx, hy⟩
  · obtain ⟨r, a, t, hx⟩ := hx
    exact (exists_image24 x (by omega) r a t v hx.2.1 (by simpa [dk_bb_pos a hx.2.1, F, replicate_succ] using hx.2.2.1)).imp
      fun y hy => ⟨r, a, t, hx, by simpa [img2, dk_bb] using hy⟩
  · obtain ⟨r, a, c, w, t, hx⟩ := hx
    exact (exists_image35 x (by omega) r a c [] w t hx.2.1 dyck_nil hx.2.2.2.2.2.2.2.1
      (by simpa [dk_bb_pos a hx.2.1] using hx.2.2.1)).imp fun y hy => ⟨r, a, c, w, t, hx, by simpa [dk_append, dk_cons, img3, dk_bb] using hy⟩
  · obtain ⟨r, a, c, t, hx⟩ := hx
    exact (exists_image24 x (by omega) r a (F c ++ t) v hx.2.1 (by simpa [dk_bb_pos a hx.2.1, F, replicate_succ] using hx.2.2.1)).imp
      fun y hy => ⟨r, a, c, t, hx, by simpa [img4, dk_bb] using hy⟩
  · obtain ⟨r, u, a, c, w, t, hx⟩ := hx
    exact (exists_image35 x (by omega) r a c u w t hx.2.2.1 hx.2.1 hx.2.2.2.2.2.1.1
      (by simpa [dk_bb_pos a hx.2.2.1] using hx.2.2.2.1)).imp fun y hy => ⟨r, u, a, c, w, t, hx, by simpa [dk_append, dk_cons, img5, dk_bb] using hy⟩
  · obtain ⟨r, b, w, t, hx⟩ := hx
    exact (exists_image6 p x hn r b w t hx).imp fun y hy => ⟨r, b, w, t, hx, hy⟩
  · obtain ⟨r, c, b, e, w, t, hx⟩ := hx
    exact (exists_image7 p x hn r c b e w t hx).imp fun y hy => ⟨r, c, b, e, w, t, hx, hy⟩
  · obtain ⟨r, u, c, b, e, hx⟩ := hx
    exact (exists_image8 p x hn r u c b e hx).imp fun y hy => ⟨r, u, c, b, e, hx, hy⟩
  · obtain ⟨r, u, c, e, hx⟩ := hx
    exact (exists_image9 p x hn r u c e hx).imp fun y hy => ⟨r, u, c, e, hx, hy⟩
theorem Q_swap_hills (hx : 2 * x.card < n) (r : ℕ) (A d B w : List Bool) (C t : List Sym) (hA : IsDyck A) (hd : IsDyck d) (hB : IsDyck B) (hw : IsDyck w) (hC : Good C) (hs : (sym x).rotate r = dk A ++ dk (true :: (d ++ [false])) ++ dk B ++ C ++ [.free] ++
      dk w ++ [.free] ++ t)
    (hi : (sym y).rotate r = dk A ++ [.free] ++ dk d ++ [.free] ++ dk B ++ C ++
      dk (true :: (w ++ [false])) ++ t) :
    ∀ s, Q s (word y) + (if s ≤ hgt d then 1 else 0) =
      Q s (word x) + (if s ≤ hgt w then 1 else 0) := by
  have := good_tail x hx r (dk A ++ (dk (true :: (d ++ [false])) ++ (dk B ++ (C ++ .free :: dk w)))) t (by simp (maxDischargeDepth := 9) [*]) (by simpa using hs)
  intro s
  rw [Q_of_symbols y r _ hi (by simp (maxDischargeDepth := 9) [*]) (by simp) s, Q_of_symbols x r _ hs (by simp (maxDischargeDepth := 9) [*]) (by simp) s]
  simp (maxDischargeDepth := 9) [SQ_append, *, bq_hill, ← hillOn_iff]
  omega
theorem Q_rule3 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat3 p x r a c w t) (hy : (sym y).rotate r = img3 a c w t) : ∀ s, Q s (word y) + (if s ≤ a - 1 then 1 else 0) =
      Q s (word x) + (if s ≤ hgt w then 1 else 0) := by
  obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx
  simpa using Q_swap_hills x y (by omega) r [] (bb (a - 1)) [] w (F c) t
    dyck_nil (dyck_bb _) dyck_nil hw.1 (good_F c)
    (by simpa [← bb_hill a ha, dk_bb_pos a ha, dk_append, dk_cons] using hs)
    (by simpa [img3, dk_bb, dk_append, dk_cons] using hy)
theorem Q_rule5 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat5 p x r u a c w t) (hy : (sym y).rotate r = img5 u a c w t) : ∀ s, Q s (word y) + (if s ≤ a - 1 then 1 else 0) =
      Q s (word x) + (if s ≤ hgt w then 1 else 0) := by
  obtain ⟨hr, hu, ha, hs, hp, hw, rest⟩ := hx
  simpa using Q_swap_hills x y (by omega) r u (bb (a - 1)) [] w (F c) t
    hu (dyck_bb _) dyck_nil hw.1 (good_F c)
    (by simpa [← bb_hill a ha, dk_bb_pos a ha, dk_append, dk_cons] using hs)
    (by simpa [img5, dk_bb, dk_append, dk_cons] using hy)
theorem Q_rule6 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r b : ℕ) (w : List Bool) (t : List Sym) (hx : pat6 p x r b w t) (hy : (sym y).rotate r = img6 b w t) : ∀ s, Q s (word y) + (if s ≤ b - 1 then 1 else 0) =
      Q s (word x) + (if s ≤ hgt w then 1 else 0) := by
  obtain ⟨hr, hb, hs, hp, hw, rest⟩ := hx
  simpa using Q_swap_hills x y (by omega) r [] (bb (b - 1)) [true, false] w [] t
    dyck_nil (dyck_bb _) (dyck_hill [] dyck_nil) hw.1 good_nil
    (by simpa [← bb_hill b hb, dk_bb_pos b hb, dk_append, dk_cons] using hs)
    (by simpa [img6, dk_bb, dk_append, dk_cons] using hy)
theorem Q_rule7 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r c b e : ℕ) (w : List Bool) (t : List Sym) (hx : pat7 p x r c b e w t) (hy : (sym y).rotate r = img7 c b e w t) : ∀ s, Q s (word y) + (if s ≤ 0 then 1 else 0) =
      Q s (word x) + (if s ≤ hgt w then 1 else 0) := by
  obtain ⟨hr, hs, hp, hw, rest⟩ := hx
  simpa [show hgt [] = 0 from height_bb 0] using Q_swap_hills x y (by omega) r [] [] [] w (F c ++ [.free] ++ dk (bb b) ++ F e) t
    dyck_nil dyck_nil dyck_nil hw.1 (by simp (maxDischargeDepth := 9))
    (by simpa [dk_bb, dk_append, dk_cons] using hs)
    (by simpa [img7, dk_bb, dk_append, dk_cons] using hy)
theorem Q_source_block (hx : 2 * x.card < n) (r : ℕ) (P : List Sym) (w : List Bool) (t : List Sym) (hP : Good P) (hw : IsDyck w) (hs : (sym x).rotate r = P ++ [.free] ++ dk w ++ [.free] ++ t) : Good t ∧ ∀ s, Q s (word x) = SQ s P + bq s w + SQ s t := by
  have ht : Good t := good_tail x hx r (P ++ (.free :: dk w)) t (by simp [*]) (by simpa using hs)
  refine ⟨ht, fun s => ?_⟩
  rw [Q_of_symbols x r _ hs (by simp (maxDischargeDepth := 9) [*]) (by simp) s]
  simp (maxDischargeDepth := 9) [SQ_append, *]; try omega
theorem source3 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat3 p x r a c w t) : Good t ∧ ∀ s, Q s (word x) = bq s w + bq s (bb a) + SQ s t := by
  obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx
  obtain ⟨ht, hQ⟩ := Q_source_block x (by omega) r (dk (bb a) ++ F c) w t (by simp) hw.1
    (by simpa [dk_bb_pos a ha] using hs)
  exact ⟨ht, fun s => by rw [hQ]; simp [SQ_append]; omega⟩
theorem source5 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat5 p x r u a c w t) : Good t ∧ ∀ s, Q s (word x) = bq s w + bq s u + bq s (bb a) + SQ s t := by
  obtain ⟨hr, hu, ha, hs, hp, hw, rest⟩ := hx
  obtain ⟨ht, hQ⟩ := Q_source_block x (by omega) r (dk u ++ dk (bb a) ++ F c) w t
    (by simp (maxDischargeDepth := 9) [hu]) hw.1 (by simpa [dk_bb_pos a ha] using hs)
  exact ⟨ht, fun s => by rw [hQ]; simp [SQ_append, hu]; omega⟩
theorem source6 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r b : ℕ) (w : List Bool) (t : List Sym) (hx : pat6 p x r b w t) : Good t ∧ ∀ s, Q s (word x) = bq s w + bq s (bb b) + bq s (bb 1) + SQ s t := by
  obtain ⟨hr, hb, hs, hp, hw, rest⟩ := hx
  obtain ⟨ht, hQ⟩ := Q_source_block x (by omega) r (dk (bb b) ++ dk (bb 1)) w t (by simp) hw.1
    (by simpa [dk_bb_pos b hb, show dk (bb 1) = [.one, .zero] from rfl] using hs)
  exact ⟨ht, fun s => by rw [hQ]; simp [SQ_append, -bq_bb]; omega⟩
theorem source7 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r c b e : ℕ) (w : List Bool) (t : List Sym) (hx : pat7 p x r c b e w t) : Good t ∧ ∀ s, Q s (word x) = bq s w + bq s (bb b) + bq s (bb 1) + SQ s t := by
  obtain ⟨hr, hs, hp, hw, rest⟩ := hx
  obtain ⟨ht, hQ⟩ := Q_source_block x (by omega) r (dk (bb 1) ++ F c ++ [.free] ++ dk (bb b) ++ F e) w t
    (by simp (maxDischargeDepth := 9)) hw.1 (by simpa [dk_bb, O, Z] using hs)
  exact ⟨ht, fun s => by rw [hQ]; simp (maxDischargeDepth := 9) [SQ_append, -bq_bb]; omega⟩
theorem count_r10_le : ∀ L : List Bool, (r10 L).count true ≤ L.count true
  | [] => by simp
  | [true] => by simp
  | false :: L => by simpa using count_r10_le L
  | true :: false :: L => by have := count_r10_le L; simp only [r10_tf, count_cons] at *; omega
  | true :: true :: L => by
    have hh := count_r10_le (true :: L)
    simpa only [r10_tt, count_cons, beq_self_eq_true, ↓reduceIte] using Nat.add_le_add_right hh 1
theorem bq_step_le (s : ℕ) (L : List Bool) : bq (s + 1) L ≤ bq s L := by
  simpa only [bq, Function.iterate_succ_apply'] using count_r10_le (r10^[s] L)
theorem SQ_step_le (s : ℕ) (L : List Sym) : SQ (s + 1) L ≤ SQ s L := bq_step_le s _
def SG (s : ℕ) (L : List Sym) : ℕ := SQ s L - SQ (s + 1) L
@[simp] theorem SG_nil (s : ℕ) : SG s [] = 0 := by simp [SG]
@[simp] theorem SG_free_cons (s : ℕ) (L : List Sym) : SG s (.free :: L) = SG s L := by simp [SG]
theorem SG_append (s : ℕ) (A B : List Sym) (hA : Good A) : SG s (A ++ B) = SG s A + SG s B := by
  have := SQ_step_le s A
  have := SQ_step_le s B
  simp only [SG, SQ_append _ _ _ hA]; omega
theorem SG_dk_antitone (D : List Bool) (hD : IsDyck D) (s : ℕ) : SG (s + 1) (dk D) ≤ SG s (dk D) := by
  simp only [SG, SQ_dk, ← Glider.gamma_VW D hD, ← countP_eq_length_filter]
  exact countP_mono_left fun g _ hh => by simp at hh ⊢; omega
theorem SG_symU_antitone (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (s : ℕ) : SG (s + 1) (symU Ds) ≤ SG s (symU Ds) := by
  induction Ds with
  | nil => simp
  | cons D Ds ih =>
    simp only [forall_mem_cons] at hD
    simp only [symU_cons, SG_free_cons, SG_append _ _ _ (good_dk _ hD.1)]
    exact Nat.add_le_add (SG_dk_antitone D hD.1 s) (ih hD.2)
theorem SG_antitone (L : List Sym) (h : Good L) : Antitone (fun s => SG s L) := by
  obtain ⟨D, Ds, hd, hds, rfl⟩ := good_blocks L h
  refine antitone_nat_of_succ_le fun s => ?_
  simp only [SG_append _ _ _ (good_dk _ hd)]
  exact Nat.add_le_add (SG_dk_antitone D hd s) (SG_symU_antitone Ds hds s)
theorem bq_first_drop (w : List Bool) (hw : Dp w) : 0 < bq 0 w - bq 1 w := by
  have hp := height_pos w hw
  have hn : r10^[hgt w - 1] w ≠ [] := ((hillOn_iff w hw.1 (hgt w)).mpr le_rfl).resolve_left (by omega)
  obtain ⟨u, he⟩ := (hw.1.iterate_r10 (hgt w - 1)).shape hn
  have hc : 0 < bq (hgt w - 1) w := by simp [bq, he]
  have hpos : 0 < SG (hgt w - 1) (dk w) := by
    simpa [SG, show hgt w - 1 + 1 = hgt w by omega, bq_zero_of_height_le w hw.1 (hgt w) le_rfl] using hc
  simpa [SG] using lt_of_lt_of_le hpos (SG_antitone _ (good_dk w hw.1) (Nat.zero_le (hgt w - 1)))
theorem vv_min_le_mem (hx : 2 * x.card < n) (hnu : 0 < nuV x) (v : ℕ) (hv : v ∈ Vl (word x)) : vv x 1 ≤ v := by
  have he := asc_vv x hx 0 hnu
  have hm := (asc_mem _ _).mpr hv
  have hp : (asc (Vl (word x))).Pairwise (· ≤ ·) := pairwise_mergeSort' _ _
  cases hh : asc (Vl (word x)) with
  | nil => simp [hh] at hm
  | cons a as =>
    rw [hh] at he hp hm
    simp only [getD_cons_zero, Nat.zero_add] at he
    rcases mem_cons.mp hm with rfl | hm
    · omega
    · have hh := (pairwise_cons.mp hp).1 v hm
      omega
theorem gap_below_min (hx : 2 * x.card < n) (hnu : 0 < nuV x) (s : ℕ) (hs : s < vv x 1) : gap (word x) s = nuV x := by
  rw [← Vl_count_gt _ (gap_antitone x hx)]
  have hh : (Vl (word x)).countP (fun v => decide (s < v)) = (Vl (word x)).length := by
    apply countP_eq_length.mpr
    intro v hv
    simp only [decide_eq_true_eq]
    have := vv_min_le_mem x hx hnu v hv
    omega
  simpa only [Vl_length, nuV] using hh
theorem gap_before_third (hx : 2 * x.card < n) (hv : V23 x) : gap (word x) (vv x 3 - 1) + 2 = nuV x := by
  obtain ⟨cs, he, h12, hcs⟩ := asc3 x hx hv
  have h23 := hv.2
  have hlen : (asc (Vl (word x))).length = nuV x := by simp [asc, nuV]
  have hc := (mergeSort_perm (Vl (word x)) (fun a b => decide (a ≤ b))).countP_eq
    (fun v => decide (vv x 3 - 1 < v))
  change (asc _).countP _ = _ at hc
  rw [he, countP_cons, countP_cons, countP_cons,
    countP_eq_length.2 (fun d hd => by have := hcs d hd; simp; omega),
    Vl_count_gt _ (gap_antitone x hx)] at hc
  rw [he] at hlen
  simp [show ¬vv x 3 - 1 < vv x 1 by omega, show ¬vv x 3 - 1 < vv x 2 by omega,
    show vv x 3 - 1 < vv x 3 by omega] at hc hlen
  omega
theorem gap_add_formula (A B : List Sym) (hQ : ∀ s, Q s (word x) = SQ s A + SQ s B) (s : ℕ) : gap (word x) s = SG s A + SG s B := by
  have ha := SQ_step_le s A
  have hb := SQ_step_le s B
  simp only [gap, hQ, SG]
  omega
theorem height_at_least_min (hx : 2 * x.card < n) (w : List Bool) (hw : Dp w) (R : List Sym) (hR : Good R) (hQ : ∀ s, Q s (word x) = bq s w + SQ s R) : vv x 1 ≤ hgt w := by
  have hg (s : ℕ) : gap (word x) s = SG s (dk w) + SG s R :=
    gap_add_formula x (dk w) R (by simpa only [SQ_dk] using hQ) s
  have hp : 0 < SG 0 (dk w) := by simpa only [SG, SQ_dk] using bq_first_drop w hw
  have hnu : 0 < nuV x := by have := hg 0; change 0 < gap (word x) 0; omega
  by_contra hh
  have hsmall := gap_below_min x hx hnu (hgt w) (by omega)
  have hz : SG (hgt w) (dk w) = 0 := by
    simp only [SG, SQ_dk, bq_zero_of_height_le w hw.1 (hgt w) le_rfl, Nat.zero_sub]
  have hm := SG_antitone R hR (show 0 ≤ hgt w by omega)
  change SG (hgt w) R ≤ SG 0 R at hm
  have h0 := hg 0
  have h1 := hg (hgt w)
  change gap (word x) (hgt w) = gap (word x) 0 at hsmall
  omega
theorem part3 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat3 p x r a c w t) (hy : (sym y).rotate r = img3 a c w t) : PLT (psiX x) (psiX y) := by
  have hc := rule_card 3 false p x y hn ⟨r, a, c, w, t, hx, hy⟩
  have hQ := Q_rule3 p x y hn r a c w t hx hy
  obtain ⟨ht, hsrc⟩ := source3 p x hn r a c w t hx
  obtain ⟨-, ha, -, -, hav, -, -, hw⟩ := hx
  have := height_at_least_min x (by omega) w hw (dk (bb a) ++ t) (good_append _ _ (good_dk _ (dyck_bb a)) ht)
    fun s => by simp [SQ_append _ _ _ (good_dk _ (dyck_bb a)), hsrc]; omega
  exact increase_of_counts x y (by omega) (by omega) (a - 1) (hgt w) (by omega) hQ
theorem part5_increase (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat5 p x r u a c w t) (hy : (sym y).rotate r = img5 u a c w t) : PLT (psiX x) (psiX y) := by
  have hc := rule_card 5 false p x y hn ⟨r, u, a, c, w, t, hx, hy⟩
  have hQ := Q_rule5 p x y hn r u a c w t hx hy
  obtain ⟨ht, hsrc⟩ := source5 p x hn r u a c w t hx
  obtain ⟨-, hu, ha, -, -, hw, -, hav, -⟩ := hx
  have hR := good_append _ _ (good_dk _ hu) (good_dk _ (dyck_bb a))
  have := height_at_least_min x (by omega) w hw (dk u ++ dk (bb a) ++ t) (good_append _ _ hR ht)
    fun s => by rw [SQ_append _ _ _ hR, SQ_append _ _ _ (good_dk _ hu)]; simp [hsrc]; omega
  exact increase_of_counts x y (by omega) (by omega) (a - 1) (hgt w) (by omega) hQ
@[simp] theorem SG_bb (s a : ℕ) : SG s (dk (bb a)) = if s < a then 1 else 0 := by
  simp only [SG, SQ_dk, bq_bb]
  split_ifs <;> omega
theorem third_core (hx : 2 * x.card < n) (hv : V23 x) (w : List Bool) (hw : Dp w) (R : List Sym) (hR : Good R) (K : ℕ → ℕ) (hg : ∀ s, gap (word x) s = SG s (dk w) + K s + SG s R) (hle : hgt w ≤ vv x 3 - 1) : SG 0 (dk w) + K 0 ≤ K (vv x 3 - 1) + 2 := by
  have h0 := hg 0
  have h1 := hg (vv x 3 - 1)
  have hwz : SG (vv x 3 - 1) (dk w) = 0 := by simp [SG, bq_zero_of_height_le w hw.1 _ hle]
  have hm := SG_antitone R hR (Nat.zero_le (vv x 3 - 1))
  have ht := gap_before_third x hx hv
  change gap (word x) (vv x 3 - 1) + 2 = gap (word x) 0 at ht
  simp only at hm
  omega
theorem height_at_least_third (hx : 2 * x.card < n) (hv : V23 x) (b : ℕ) (hb : b = vv x 2) (w : List Bool) (hw : Dp w) (R : List Sym) (hR : Good R) (hQ : ∀ s, Q s (word x) = bq s w + bq s (bb b) + bq s (bb 1) + SQ s R) : vv x 3 ≤ hgt w := by
  have hp : 0 < b := hb ▸ vv2_pos x hx hv
  have hB := good_append _ _ (good_dk _ (dyck_bb b)) (good_dk _ (dyck_bb 1))
  by_contra hlt
  have h := third_core x hx hv w hw R hR (fun s => SG s (dk (bb b)) + SG s (dk (bb 1))) (fun s => by
    have hh := gap_add_formula x (dk w) (dk (bb b) ++ dk (bb 1) ++ R) (fun s => by
      rw [SQ_append _ _ _ hB, SQ_append _ _ _ (good_dk _ (dyck_bb b))]; simp only [SQ_dk, hQ s]; ring) s
    rw [SG_append _ _ _ hB, SG_append _ _ _ (good_dk _ (dyck_bb b))] at hh; rw [hh]; ring) (by omega)
  have := bq_first_drop w hw
  have := hv.2
  simp only [SG_bb, show ¬vv x 3 - 1 < b by omega, show ¬vv x 3 - 1 < 1 by omega, hp, Nat.zero_lt_one, ↓reduceIte] at h
  simp [SG] at h
  omega
theorem height_append (u w : List Bool) (hu : IsDyck u) (hw : IsDyck w) : hgt (u ++ w) = max (hgt u) (hgt w) := by
  have hh (s : ℕ) : hillOn (u ++ w) s ↔ hillOn u s ∨ hillOn w s := by
    simp only [hillOn, MMN.iterate_r10_append hu hw, ne_eq, append_eq_nil_iff,
      not_and_or]
    tauto
  have he (s : ℕ) : s ≤ hgt (u ++ w) ↔ s ≤ hgt u ∨ s ≤ hgt w := by
    simpa only [hillOn_iff (u ++ w) (dyck_append hu hw), hillOn_iff u hu, hillOn_iff w hw] using hh s
  have h0 := (he (hgt (u ++ w))).mp le_rfl
  have h1 := (he (hgt u)).mpr (Or.inl le_rfl)
  have h2 := (he (hgt w)).mpr (Or.inr le_rfl)
  omega
theorem source8 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool) (c b e : ℕ) (hx : pat8 p x r u c b e) : ∀ s, Q s (word x) = bq s u + bq s (bb b) + bq s (bb 1) + SQ s [] := by
  obtain ⟨hr, hu, hb, hs, hp, rest⟩ := hx
  intro s
  rw [Q_of_symbols x r (dk u ++ dk (bb 1) ++ [.free] ++ F c ++ dk (bb b) ++ F e ++ [.free])
    (by simpa [dk_bb_pos b hb, show dk (bb 1) = [.one, .zero] from rfl] using hs)
    (by simp (maxDischargeDepth := 20) [hu.1]) (by simp) s]
  simp (maxDischargeDepth := 20) [SQ_append, hu.1]; omega
theorem Q_rule8 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool) (c b e : ℕ) (hx : pat8 p x r u c b e) (hy : (sym y).rotate r = img8 u c b e) : ∀ s, Q s (word y) + (if s ≤ b - 1 then 1 else 0) =
      Q s (word x) + (if s ≤ hgt u then 1 else 0) := by
  have hsrc := source8 p x hn r u c b e hx
  obtain ⟨hr, hu, hb, hs, hp, rest⟩ := hx
  let A := dk u ++ [.one, .zero, .zero] ++ F c ++ [.free] ++ dk (bb (b - 1)) ++ [.free] ++ F e
  have hty : (sym y).rotate (r + A.length) = dk (true :: ((u ++ bb 1) ++ [false])) ++ F c ++ [.free] ++
      dk (bb (b - 1)) ++ [.free] ++ F e := by
    rw [← rotate_rotate, hy, show img8 u c b e = A ++ [.one] by simp [img8, A, dk_bb],
      rotate_append_length_eq]
    simp [A, dk_append, dk_cons, dk, bb]
  have hu1 := dyck_append hu.1 (dyck_bb 1)
  have hh : hgt (u ++ bb 1) = hgt u := by
    rw [height_append u (bb 1) hu.1 (dyck_bb 1), height_bb]
    have := height_pos u hu
    omega
  have hq := bq_append hu.1 (dyck_bb 1)
  generalize u ++ bb 1 = D at hu1 hh hq hty
  intro s
  rw [Q_of_symbols y _ _ hty (by simp (maxDischargeDepth := 20) [hu1]) (by simp) s, hsrc s]
  simp (maxDischargeDepth := 20) [SQ_append, hu1, bq_hill hu1, hq, hillOn_iff _ hu1, hh]
  split_ifs <;> omega
end
theorem part678 (i : ℕ) (hi : i = 6 ∨ i = 7 ∨ i = 8) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (h : Rel i false p x y) : Gap2 x.card (psiX x) (psiX y) := by
  have hc := rule_card i false p x y hn h
  rcases hi with rfl | rfl | rfl
  · obtain ⟨r, b, w, t, hx, hy⟩ := h
    obtain ⟨ht, hsrc⟩ := source6 p x hn r b w t hx
    have hQ := Q_rule6 p x y hn r b w t hx hy
    obtain ⟨-, hb, -, -, hw, -, hv, hbv⟩ := hx
    exact gap_of_counts x y (by omega) (by omega) hv (b - 1) (hgt w) (by omega)
      (height_at_least_third x (by omega) hv b hbv w hw t ht hsrc) hQ
  · obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
    obtain ⟨ht, hsrc⟩ := source7 p x hn r c b e w t hx
    have hQ := Q_rule7 p x y hn r c b e w t hx hy
    obtain ⟨-, -, -, hw, hv, hbv, -⟩ := hx
    have := vv2_pos x (by omega) hv
    exact gap_of_counts x y (by omega) (by omega) hv 0 (hgt w) (by omega)
      (height_at_least_third x (by omega) hv b hbv w hw t ht hsrc) hQ
  · obtain ⟨r, u, c, b, e, hx, hy⟩ := h
    have hsrc := source8 p x hn r u c b e hx
    have hQ := Q_rule8 p x y hn r u c b e hx hy
    obtain ⟨-, hu, hb, -, -, hv, hbv, -⟩ := hx
    exact gap_of_counts x y (by omega) (by omega) hv (b - 1) (hgt u) (by omega)
      (height_at_least_third x (by omega) hv b hbv u hu [] good_nil hsrc) hQ
theorem zero_loss : ∀ L : List Bool, L.getLast? ≠ some true → (r10 L).count true = L.count true → L = replicate L.length false
  | [], _, _ => rfl
  | [true], hl, _ => by simp at hl
  | false :: L, hl, he => by simpa [replicate_succ] using zero_loss L (by cases L <;> simpa using hl) (by simpa using he)
  | true :: false :: L, _, he => by have := count_r10_le L; simp at he; omega
  | true :: true :: L, hl, he => by simpa [replicate_succ] using zero_loss (true :: L) (by simpa using hl) (by simpa using he)
theorem initial_true_run : ∀ L : List Bool, ∃ a, L = replicate a true ∨ ∃ t, L = replicate a true ++ false :: t
  | [] => ⟨0, Or.inl (by simp)⟩
  | false :: L => ⟨0, Or.inr ⟨L, by simp⟩⟩
  | true :: L => by
    obtain ⟨a, ha | ⟨t, ht⟩⟩ := initial_true_run L
    · exact ⟨a + 1, Or.inl (by simp [replicate_succ, ha])⟩
    · exact ⟨a + 1, Or.inr ⟨t, by simp [replicate_succ, ht]⟩⟩
theorem r10_true_run (a : ℕ) (t : List Bool) : r10 (replicate (a + 1) true ++ false :: t) = replicate a true ++ r10 t := by
  induction a with
  | zero => simp
  | succ a ih =>
    simpa only [replicate_succ, cons_append, r10_tt] using congrArg (true :: ·) ih
theorem one_peak_mountain (w : List Bool) (hw : Dp w) (hp : bq 0 w - bq 1 w = 1) : w = bb (hgt w) := by
  have hh := hw.1.1
  obtain ⟨a, ha | ⟨t, he⟩⟩ := initial_true_run w
  · simp [ha, ht_count, count_replicate] at hh; exact (hw.2 (by simp [ha]; omega)).elim
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; have := hw.1.2 1; simp [he] at this)
  obtain ⟨m, hm⟩ := hw.1.shape hw.2
  change w.count true - (r10 w).count true = 1 at hp
  rw [he, r10_true_run] at hp
  have ht := zero_loss t (fun h => by cases t <;> [simp at h; (have := congrArg getLast? (he.symm.trans hm); simp [h, getLast?_cons, getLast?_append] at this)])
    (by have := count_r10_le t; simp at hp; omega)
  rw [he, ht, ht_count] at hh
  simp [count_replicate] at hh
  have : w = bb (k + 1) := by rw [he, bb, show k + 1 = t.length + 1 by omega, replicate_succ (a := false), ← ht]
  rw [this, height_bb]
theorem mem_below_third (hx : 2 * x.card < n) (hv : V23 x) (v : ℕ) (hm : v ∈ Vl (word x)) (hlo : v ≠ vv x 1) (hhi : v < vv x 3) : v = vv x 2 := by
  obtain ⟨cs, he, -, hcs⟩ := asc3 x hx hv
  have hm' := (asc_mem _ _).mpr hm
  rw [he] at hm'
  simp only [mem_cons] at hm'
  rcases hm' with h | h | h | h <;> first | omega | exact h | exact absurd (hcs v h) (by omega)
theorem low_receiver_one_peak (hx : 2 * x.card < n) (hv : V23 x) (w : List Bool) (hw : Dp w) (R : List Sym) (hR : Good R) (hQ : ∀ s, Q s (word x) = bq s w + bq s (bb 1) + SQ s R) (hlt : hgt w < vv x 3) : bq 0 w - bq 1 w = 1 := by
  have h := third_core x hx hv w hw R hR (fun s => SG s (dk (bb 1))) (fun s => by
    have hh := gap_add_formula x (dk w) (dk (bb 1) ++ R) (fun s => by
      rw [SQ_append _ _ _ (good_dk _ (dyck_bb 1))]; simp only [SQ_dk, hQ s]; ring) s
    rw [SG_append _ _ _ (good_dk _ (dyck_bb 1))] at hh; rw [hh]; ring) (by omega)
  have := bq_first_drop w hw
  have := vv2_pos x hx hv
  have := hv.2
  simp only [SG_bb, show ¬vv x 3 - 1 < 1 by omega, Nat.zero_lt_one, ↓reduceIte] at h
  simp [SG] at h
  omega
theorem part5 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat5 p x r u a c w t) (hy : (sym y).rotate r = img5 u a c w t) : PLT (psiX x) (psiX y) ∧
      (a = 1 ∧ V23 x ∧ w ≠ [true, false] → Gap2 x.card (psiX x) (psiX y)) := by
  refine ⟨part5_increase p x y hn r u a c w t hx hy, ?_⟩
  rintro ⟨ha1, hv, hwten⟩
  have hc := rule_card 5 false p x y hn ⟨r, u, a, c, w, t, hx, hy⟩
  have hQ := Q_rule5 p x y hn r u a c w t hx hy
  obtain ⟨ht, hsrc⟩ := source5 p x hn r u a c w t hx
  obtain ⟨hr, hu, ha, hs, hp, hw, htf, hav, hodd, hac, hex1, hex2⟩ := hx
  have hQ0 : ∀ s, Q s (word y) + (if s ≤ 0 then 1 else 0) =
      Q s (word x) + (if s ≤ hgt w then 1 else 0) := by
    simpa only [ha1, Nat.sub_self] using hQ
  have := height_pos w hw
  have hm := mem_of_mem_erase ((vmove x y (by omega) (by omega) 0 _ (by omega) hQ0).2.1.resolve_left (by omega))
  have hheight : vv x 3 ≤ hgt w := by
    by_contra hh
    have hmount := one_peak_mountain w hw (low_receiver_one_peak x (by omega) hv w hw (dk u ++ t)
      (good_append _ _ (good_dk _ hu) ht) (fun s => by
        rw [SQ_append _ _ _ (good_dk _ hu), SQ_dk]; have hh := hsrc s; rw [ha1] at hh; omega) (by omega))
    have he := mem_below_third x (by omega) hv (hgt w) hm (fun he => hwten (by rw [hmount, he, ← hav, ha1]; rfl)) (by omega)
    exact hex2.elim (· ⟨ha1, hv, by rw [hmount, he]⟩) (hwten ·.2)
  have hb := vv2_pos x (by omega) hv
  exact gap_of_counts x y (by omega) (by omega) hv 0 (hgt w) (by omega) hheight hQ0
theorem delimiter_unique (A B X Y : List Sym) (hA : .free ∉ A) (hB : .free ∉ B) (h : A ++ .free :: X = B ++ .free :: Y) : A = B ∧ X = Y := by
  induction A generalizing B with
  | nil => cases B <;> simp_all
  | cons a A ih =>
    cases B with
    | nil => simp only [nil_append, cons_append, cons.injEq] at h; simp [h.1] at hA
    | cons b B =>
      simp only [cons_append, cons.injEq, mem_cons, not_or] at h hA hB
      obtain ⟨rfl, rfl⟩ := ih B hA.2 hB.2 h.2; simp [h.1]
theorem symbol_get (r : ℕ) (L : List Sym) (he : (sym x).rotate r = L) (j : ℕ) (hj : j < L.length) : symAt x ((r + j : ℕ) : Fin n) = L[j] := by
  subst he
  simp only [getElem_rotate, sym, List.getElem_ofFn, length_ofFn]
  congr 1; ext; rw [Fin.val_natCast, Nat.add_comm]
def NextFree (x : Finset (Fin n)) (p : Fin n) (d : ℕ) : Prop :=
  symAt x (p + (d : Fin n)) = .free ∧ ∀ e < d, symAt x (p + (e : Fin n)) ≠ .free
def PrevFree (x : Finset (Fin n)) (p : Fin n) (d : ℕ) : Prop :=
  symAt x (p - (d : Fin n)) = .free ∧ ∀ e < d, symAt x (p - (e : Fin n)) ≠ .free
theorem nextFree_unique (d e : ℕ) (hd : NextFree x p d) (he : NextFree x p e) : d = e := by
  rcases lt_trichotomy d e with h | h | h; exacts [(he.2 d h hd.1).elim, h, (hd.2 e h he.1).elim]
theorem prevFree_unique (d e : ℕ) (hd : PrevFree x p d) (he : PrevFree x p e) : d = e := by
  rcases lt_trichotomy d e with h | h | h; exacts [(he.2 d h hd.1).elim, h, (hd.2 e h he.1).elim]
theorem nextFree_prefix (r j : ℕ) (A B : List Sym) (he : (sym x).rotate r = A ++ .free :: B) (ha : .free ∉ A) (hj : j < A.length) (hp : ((r + j : ℕ) : Fin n) = p) : NextFree x p (A.length - j) := by
  constructor
  · rw [← hp, ← Nat.cast_add, show r + j + (A.length - j) = r + A.length by omega]
    simpa using symbol_get x r _ he A.length (by simp)
  · intro e he' hf
    have hje : j + e < A.length := by omega
    rw [← hp, show ((r + j : ℕ) : Fin n) + e = ((r + (j + e) : ℕ) : Fin n) by push_cast; ring,
      symbol_get x r _ he (j + e) (by simp; omega), getElem_append_left hje] at hf
    exact ha (hf ▸ getElem_mem hje)
theorem anchor_fixed_length (r r' : ℕ) (A A' B B' : List Sym) (hr : r < n) (hr' : r' < n) (he : (sym x).rotate r = A ++ .free :: B) (he' : (sym x).rotate r' = A' ++ .free :: B') (ha : .free ∉ A) (ha' : .free ∉ A') (hl : A.length = A'.length) (j j' : ℕ) (hj : j < A.length) (hj' : j' < A'.length) (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) : r = r' := by
  have hh := nextFree_unique x p _ _ (nextFree_prefix x p r j A B he ha hj hp)
    (nextFree_prefix x p r' j' A' B' he' ha' hj' hp')
  obtain rfl : j = j' := by omega
  exact cast_cancel hr hr' (hp.trans hp'.symm)
theorem prevFree_prefix (r j : ℕ) (A B : List Sym) (he : (sym x).rotate r = A ++ .free :: B) (ha : .free ∉ A) (hlast : (A ++ .free :: B).getLast? = some .free) (hj : j < A.length) (hp : ((r + j : ℕ) : Fin n) = p) : PrevFree x p (j + 1) := by
  have hl : (A ++ .free :: B).length = n := by rw [← he]; simp
  have hn0 : 0 < n := Nat.pos_of_neZero n
  have hpos : p - ((j + 1 : ℕ) : Fin n) = ((r + (n - 1) : ℕ) : Fin n) := by
    calc
      p - ((j + 1 : ℕ) : Fin n) = (r : Fin n) - 1 := by rw [← hp]; push_cast; ring
      _ = (r : Fin n) + ((n - 1 : ℕ) : Fin n) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        simp [sub_eq_add_neg]
      _ = ((r + (n - 1) : ℕ) : Fin n) := by push_cast; rfl
  constructor
  · rw [hpos, symbol_get x r _ he (n - 1) (by omega)]
    rw [getLast?_eq_getElem?, hl, getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  · intro e he' hf
    have hje : j - e < A.length := by omega
    have hpos' : p - (e : Fin n) = ((r + (j - e) : ℕ) : Fin n) := by
      rw [← hp, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : e ≤ j)]
      ring
    rw [hpos'] at hf
    have hh := symbol_get x r _ he (j - e) (by simp; omega)
    rw [getElem_append_left hje] at hh
    exact ha (by rw [← hf, hh]; exact getElem_mem hje)
theorem anchor_last_free (r r' : ℕ) (A A' B B' : List Sym) (hr : r < n) (hr' : r' < n) (he : (sym x).rotate r = A ++ .free :: B) (he' : (sym x).rotate r' = A' ++ .free :: B') (ha : .free ∉ A) (ha' : .free ∉ A') (hlast : (A ++ .free :: B).getLast? = some .free) (hlast' : (A' ++ .free :: B').getLast? = some .free) (j j' : ℕ) (hj : j < A.length) (hj' : j' < A'.length) (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) : r = r' := by
  have hh := prevFree_unique x p _ _ (prevFree_prefix x p r j A B he ha hlast hj hp)
    (prevFree_prefix x p r' j' A' B' he' ha' hlast' hj' hp')
  obtain rfl : j = j' := by omega
  exact cast_cancel hr hr' (hp.trans hp'.symm)
theorem last_free_of_EndsF (A t : List Sym) (ht : EndsF t) : (A ++ [Sym.free] ++ t).getLast? = some Sym.free := by
  rcases ht with rfl | ht <;> simp [getLast?_append, getLast?_cons, *]
theorem F_snoc (m : ℕ) : F m ++ [.free] = .free :: F m := by
  simp [F, ← replicate_succ', replicate_succ]
theorem free_run_unique (m m' : ℕ) (X Y : List Sym) (hX : X.head? = some .one) (hY : Y.head? = some .one) (he : F m ++ X = F m' ++ Y) : m = m' ∧ X = Y := by
  induction m generalizing m' with
  | zero =>
    cases m' with
    | zero => simpa [F] using he
    | succ m' =>
      have hh := congrArg head? he
      simp [F, replicate_succ, hX] at hh
  | succ m ih =>
    cases m' with
    | zero =>
      have hh := congrArg head? he
      simp [F, replicate_succ, hY] at hh
    | succ m' =>
      have hh : F m ++ X = F m' ++ Y := by simpa [F, replicate_succ] using he
      obtain ⟨hm, hxy⟩ := ih m' hh
      exact ⟨by omega, hxy⟩
theorem dk_head_one (w : List Bool) (hw : Dp w) : (dk w).head? = some .one := by
  obtain ⟨m, he⟩ := hw.1.shape hw.2
  simp [he, dk]
theorem dk_injective : Function.Injective dk := by
  intro u v he
  simpa only [readBits_dk] using congrArg readBits he
theorem free_dyck_tail_unique (c c' : ℕ) (w w' : List Bool) (t t' : List Sym) (hw : Dp w) (hw' : Dp w') (he : F c ++ [.free] ++ dk w ++ [.free] ++ t = F c' ++ [.free] ++ dk w' ++ [.free] ++ t') : c = c' ∧ w = w' ∧ t = t' := by
  have hhead (D : List Bool) (hD : Dp D) (R : List Sym) :
      (dk D ++ .free :: R).head? = some .one := by
    rw [head?_append, dk_head_one D hD]; rfl
  have hh : F (c + 1) ++ (dk w ++ .free :: t) = F (c' + 1) ++ (dk w' ++ .free :: t') := by
    simpa only [F, replicate_succ', append_assoc, singleton_append, cons_append, nil_append] using he
  obtain ⟨hc, hr⟩ := free_run_unique (c + 1) (c' + 1) _ _ (hhead w hw t) (hhead w' hw' t') hh
  obtain ⟨hd, ht⟩ := delimiter_unique (dk w) (dk w') t t' (free_not_mem_dk w) (free_not_mem_dk w') hr
  exact ⟨by omega, dk_injective hd, ht⟩
theorem mountain_anchor (r r' a : ℕ) (B B' : List Sym) (hr : r < n) (hr' : r' < n) (he : (sym x).rotate r = dk (bb a) ++ .free :: B) (he' : (sym x).rotate r' = dk (bb a) ++ .free :: B') (j j' : ℕ) (hj : j < 2 * a) (hj' : j' < 2 * a) (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) : r = r' := by
  apply anchor_fixed_length x p r r' (dk (bb a)) (dk (bb a)) B B' hr hr' he he'
    (free_not_mem_dk _) (free_not_mem_dk _) rfl j j' _ _ hp hp'
  · simpa [dk, bb, two_mul] using hj
  · simpa [dk, bb, two_mul] using hj'
theorem dk_anchor (r r' : ℕ) (D D' : List Bool) (B B' : List Sym) (hr : r < n) (hr' : r' < n) (he : (sym x).rotate r = dk D ++ .free :: B) (he' : (sym x).rotate r' = dk D' ++ .free :: B') (hlast : (dk D ++ .free :: B).getLast? = some .free) (hlast' : (dk D' ++ .free :: B').getLast? = some .free) (j j' : ℕ) (hj : j < D.length) (hj' : j' < D'.length) (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) : r = r' := by
  exact anchor_last_free x p r r' (dk D) (dk D') B B' hr hr' he he'
    (free_not_mem_dk _) (free_not_mem_dk _) hlast hlast' j j'
    (by simpa [dk] using hj) (by simpa [dk] using hj') hp hp'
theorem equal_images_of_rotation (y y' : Finset (Fin n)) (r : ℕ) (L : List Sym) (hy : (sym y).rotate r = L) (hy' : (sym y').rotate r = L) : y = y' := by
  apply sym_injective
  exact rotate_injective r (hy.trans hy'.symm)
theorem F_cons_append (c : ℕ) (L : List Sym) : F c ++ .free :: L = .free :: (F c ++ L) := by
  simpa using congrArg (· ++ L) (F_snoc c)
theorem rule_unique_two (v : Bool) (p : Fin n) (x y y' : Finset (Fin n)) (h : Rel 2 v p x y) (h' : Rel 2 v p x y') : y = y' := by
  obtain ⟨r, a, t, ⟨hr, ha, hs, ⟨j, -, hj, hp⟩, -, rfl, -⟩, hy⟩ := h
  obtain ⟨r', a', t', ⟨hr', -, hs', ⟨j', -, hj', hp'⟩, -, rfl, -⟩, hy'⟩ := h'
  have hS : (sym x).rotate r = dk (bb (vv x 1)) ++ .free :: .free :: .free :: t := by
    simpa [dk_bb_pos _ ha, F] using hs
  have hS' : (sym x).rotate r' = dk (bb (vv x 1)) ++ .free :: .free :: .free :: t' := by
    simpa [dk_bb_pos _ ha, F] using hs'
  obtain rfl := mountain_anchor x p r r' _ _ _ hr hr' hS hS' j j' hj hj' hp hp'
  obtain rfl : t = t' := by simpa using hS.symm.trans hS'
  exact equal_images_of_rotation y y' r _ hy hy'
theorem rule_unique_four (v : Bool) (p : Fin n) (x y y' : Finset (Fin n)) (h : Rel 4 v p x y) (h' : Rel 4 v p x y') : y = y' := by
  obtain ⟨r, a, c, t, ⟨hr, ha, hs, ⟨j, -, hj, hp⟩, -, rfl, -⟩, hy⟩ := h
  obtain ⟨r', a', c', t', ⟨hr', -, hs', ⟨j', -, hj', hp'⟩, -, rfl, -⟩, hy'⟩ := h'
  have hS : (sym x).rotate r = dk (bb (vv x 1)) ++ .free :: .free :: .free :: (F c ++ t) := by
    simpa [dk_bb_pos _ ha, F] using hs
  have hS' : (sym x).rotate r' = dk (bb (vv x 1)) ++ .free :: .free :: .free :: (F c' ++ t') := by
    simpa [dk_bb_pos _ ha, F] using hs'
  obtain rfl := mountain_anchor x p r r' _ _ _ hr hr' hS hS' j j' (by omega) (by omega) hp hp'
  apply equal_images_of_rotation y y' r _ hy
  simpa [hy', img4] using (append_cancel_left (hS.symm.trans hS')).symm
theorem rule_unique_three (v : Bool) (p : Fin n) (x y y' : Finset (Fin n)) (h : Rel 3 v p x y) (h' : Rel 3 v p x y') : y = y' := by
  obtain ⟨r, a, c, w, t, ⟨hr, ha, hs, ⟨j, -, hj, hp⟩, rfl, -, -, hw⟩, hy⟩ := h
  obtain ⟨r', a', c', w', t', ⟨hr', -, hs', ⟨j', -, hj', hp'⟩, rfl, -, -, hw'⟩, hy'⟩ := h'
  have hS : (sym x).rotate r = dk (bb (vv x 1)) ++ (F c ++ [.free] ++ dk w ++ [.free] ++ t) := by
    simpa [dk_bb_pos _ ha] using hs
  have hS' : (sym x).rotate r' = dk (bb (vv x 1)) ++ (F c' ++ [.free] ++ dk w' ++ [.free] ++ t') := by
    simpa [dk_bb_pos _ ha] using hs'
  obtain rfl := mountain_anchor x p r r' _ _ _ hr hr' (by simpa [F_cons_append] using hS)
    (by simpa [F_cons_append] using hS') j j' hj hj' hp hp'
  obtain ⟨rfl, rfl, rfl⟩ := free_dyck_tail_unique c c' w w' t t' hw hw' (append_cancel_left (hS.symm.trans hS'))
  exact equal_images_of_rotation y y' r _ hy hy'
theorem rule_unique_five (v : Bool) (p : Fin n) (x y y' : Finset (Fin n)) (h : Rel 5 v p x y) (h' : Rel 5 v p x y') : y = y' := by
  obtain ⟨r, u, a, c, w, t, ⟨hr, -, ha, hs, ⟨j, hj0, hj, hp⟩, hw, htf, rfl, -⟩, hy⟩ := h
  obtain ⟨r', u', a', c', w', t', ⟨hr', -, -, hs', ⟨j', hj0', hj', hp'⟩, hw', htf', rfl, -⟩, hy'⟩ := h'
  have hS : (sym x).rotate r = dk (u ++ bb (vv x 1)) ++ (F c ++ [.free] ++ dk w ++ [.free] ++ t) := by
    simpa [dk_append, dk_bb_pos _ ha] using hs
  have hS' : (sym x).rotate r' = dk (u' ++ bb (vv x 1)) ++ (F c' ++ [.free] ++ dk w' ++ [.free] ++ t') := by
    simpa [dk_append, dk_bb_pos _ ha] using hs'
  have hl := last_free_of_EndsF (dk (u ++ bb (vv x 1)) ++ F c ++ [.free] ++ dk w) t htf
  have hl' := last_free_of_EndsF (dk (u' ++ bb (vv x 1)) ++ F c' ++ [.free] ++ dk w') t' htf'
  simp only [append_assoc, F_cons_append, cons_append, singleton_append] at hS hS' hl hl'
  obtain rfl := dk_anchor x p r r' _ _ _ _ hr hr' hS hS' hl hl' j j'
    (by simp [bb]; omega) (by simp [bb]; omega) hp hp'
  obtain ⟨hD, -⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) (hS.symm.trans hS')
  obtain rfl := append_cancel_right (dk_injective hD)
  obtain ⟨rfl, rfl, rfl⟩ := free_dyck_tail_unique c c' w w' t t' hw hw'
    (by simpa [F_cons_append] using hS.symm.trans hS')
  exact equal_images_of_rotation y y' r _ hy hy'
theorem rotation_of_single_hit (p : Fin n) (r r' j : ℕ) (hr : r < n) (hr' : r' < n) (hp : hits p r j (j + 1)) (hp' : hits p r' j (j + 1)) : r = r' := by
  obtain ⟨s, _, _, hs⟩ := hp
  obtain ⟨s', _, _, hs'⟩ := hp'
  obtain rfl : s' = s := by omega
  exact cast_cancel hr hr' (hs.trans hs'.symm)
theorem rule_unique_six (v : Bool) (p : Fin n) (x y y' : Finset (Fin n)) (h : Rel 6 v p x y) (h' : Rel 6 v p x y') : y = y' := by
  obtain ⟨r, b, w, t, ⟨hr, -, hs, hp, -, -, -, rfl⟩, hy⟩ := h
  obtain ⟨r', b', w', t', ⟨hr', -, hs', hp', -, -, -, rfl⟩, hy'⟩ := h'
  obtain rfl := rotation_of_single_hit p r r' _ hr hr' hp hp'
  obtain ⟨hww, rfl⟩ := delimiter_unique (dk w) (dk w') t t' (free_not_mem_dk _) (free_not_mem_dk _)
    (by simpa using hs.symm.trans hs')
  obtain rfl := dk_injective hww
  exact equal_images_of_rotation y y' r _ hy hy'
theorem rule_unique_seven (v : Bool) (p : Fin n) (x y y' : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (h : Rel 7 v p x y) (h' : Rel 7 v p x y') : y = y' := by
  obtain ⟨r, c, b, e, w, t, ⟨hr, hs, hp, hw, hv, rfl, -⟩, hy⟩ := h
  obtain ⟨r', c', b', e', w', t', ⟨hr', hs', hp', hw', -, rfl, -⟩, hy'⟩ := h'
  obtain rfl := rotation_of_single_hit p r r' 0 hr hr' hp hp'
  have hbd : Dp (bb (vv x 2)) := ⟨dyck_bb _, by simpa using (vv2_pos x (by omega) hv).ne'⟩
  obtain ⟨hcc, hh⟩ := free_run_unique (c + 1) (c' + 1)
    (dk (bb (vv x 2)) ++ (F (e + 1) ++ (dk w ++ .free :: t)))
    (dk (bb (vv x 2)) ++ (F (e' + 1) ++ (dk w' ++ .free :: t')))
    (by simp [head?_append, dk_head_one _ hbd]) (by simp [head?_append, dk_head_one _ hbd])
    (by simpa [F, replicate_succ', dk_bb] using hs.symm.trans hs')
  obtain rfl : c = c' := by omega
  obtain ⟨hee, hh2⟩ := free_run_unique (e + 1) (e' + 1) _ _ (by simp [head?_append, dk_head_one _ hw])
    (by simp [head?_append, dk_head_one _ hw']) (append_cancel_left hh)
  obtain rfl : e = e' := by omega
  obtain ⟨hww, rfl⟩ := delimiter_unique (dk w) (dk w') t t' (free_not_mem_dk _) (free_not_mem_dk _) hh2
  obtain rfl := dk_injective hww
  exact equal_images_of_rotation y y' r _ hy hy'
theorem anchor_u_ten (r r' : ℕ) (u u' : List Bool) (B B' : List Sym) (hr : r < n) (hr' : r' < n) (he : (sym x).rotate r = dk (u ++ [true, false]) ++ .free :: B) (he' : (sym x).rotate r' = dk (u' ++ [true, false]) ++ .free :: B') (hl : ((sym x).rotate r).getLast? = some .free) (hl' : ((sym x).rotate r').getLast? = some .free) (hp : hits p r u.length (u.length + 1)) (hp' : hits p r' u'.length (u'.length + 1)) : r = r' ∧ u = u' ∧ B = B' := by
  obtain ⟨j, _, _, hp⟩ := hp
  obtain ⟨j', _, _, hp'⟩ := hp'
  obtain rfl := dk_anchor x p r r' _ _ B B' hr hr' he he' (he ▸ hl) (he' ▸ hl') j j'
    (by simp; omega) (by simp; omega) hp hp'
  obtain ⟨hD, hB⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) (he.symm.trans he')
  exact ⟨rfl, append_cancel_right (dk_injective hD), hB⟩
theorem rule_unique_eight (v : Bool) (p : Fin n) (x y y' : Finset (Fin n)) (h : Rel 8 v p x y) (h' : Rel 8 v p x y') : y = y' := by
  obtain ⟨r, u, c, b, e, ⟨hr, -, hb, hs, hp, -, rfl, -⟩, hy⟩ := h
  obtain ⟨r', u', c', b', e', ⟨hr', -, -, hs', hp', -, rfl, -⟩, hy'⟩ := h'
  obtain ⟨rfl, rfl, he⟩ := anchor_u_ten x p r r' u u' (F c ++ (dk (bb (vv x 2)) ++ (F e ++ [.free])))
    (F c' ++ (dk (bb (vv x 2)) ++ (F e' ++ [.free]))) hr hr'
    (by simpa [dk_append, dk_cons, dk_bb_pos _ hb] using hs) (by simpa [dk_append, dk_cons, dk_bb_pos _ hb] using hs')
    (by rw [hs, getLast?_concat]) (by rw [hs', getLast?_concat]) hp hp'
  have hbd : Dp (bb (vv x 2)) := ⟨dyck_bb _, by simp; omega⟩
  obtain ⟨rfl, het⟩ := free_run_unique c c' _ _ (by simp [head?_append, dk_head_one _ hbd])
    (by simp [head?_append, dk_head_one _ hbd]) he
  obtain rfl : e = e' := by simpa [F] using congrArg length het
  exact equal_images_of_rotation y y' r _ hy hy'
theorem free_three (c : ℕ) : F c ++ F 3 = .free :: F (c + 2) := by
  simp only [F, ← replicate_add]; rfl
theorem rule_unique_nine (v : Bool) (p : Fin n) (x y y' : Finset (Fin n)) (h : Rel 9 v p x y) (h' : Rel 9 v p x y') : y = y' := by
  obtain ⟨r, u, c, e, ⟨hr, -, hs, hp, -⟩, hy⟩ := h
  obtain ⟨r', u', c', e', ⟨hr', -, hs', hp', -⟩, hy'⟩ := h'
  have h3 (c : ℕ) (L : List Sym) : F c ++ (F 3 ++ L) = .free :: (F (c + 2) ++ L) := by
    rw [← append_assoc, free_three]; rfl
  obtain ⟨rfl, rfl, he⟩ := anchor_u_ten x p r r' u u' (F (c + 2) ++ (.one :: .zero :: (F e ++ [.free])))
    (F (c' + 2) ++ (.one :: .zero :: (F e' ++ [.free]))) hr hr'
    (by simpa [dk_append, dk_cons, h3] using hs) (by simpa [dk_append, dk_cons, h3] using hs')
    (by rw [hs, getLast?_concat]) (by rw [hs', getLast?_concat]) hp hp'
  obtain ⟨hcc, het⟩ := free_run_unique (c + 2) (c' + 2) _ _ rfl rfl he
  obtain rfl : c = c' := by omega
  obtain rfl : e = e' := by simpa [F] using congrArg length het
  exact equal_images_of_rotation y y' r _ hy hy'
theorem rule_unique (i : ℕ) (v : Bool) (p : Fin n) (x y y' : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (h : Rel i v p x y) (h' : Rel i v p x y') : y = y' := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp only [Rel] at h h'
  exacts [rule_unique_one v p x y y' hn h h', rule_unique_two v p x y y' h h', rule_unique_three v p x y y' h h',
    rule_unique_four v p x y y' h h', rule_unique_five v p x y y' h h', rule_unique_six v p x y y' h h',
    rule_unique_seven v p x y y' hn h h', rule_unique_eight v p x y y' h h', rule_unique_nine v p x y y' h h']
theorem prevFree_leading (r j : ℕ) (A B : List Sym) (he : (sym x).rotate r = .free :: (A ++ .free :: B)) (ha : .free ∉ A) (hj : j ≤ A.length) (hp : ((r + j : ℕ) : Fin n) = p) : PrevFree x p j := by
  constructor
  · rw [← hp, Nat.cast_add, add_sub_cancel_right]
    simpa using symbol_get x r _ he 0 (by simp)
  · intro e hei hf
    have hk : j - e - 1 < A.length := by omega
    have hh := symbol_get x r _ he ((j - e - 1) + 1) (by simp; omega)
    rw [show r + (j - e - 1 + 1) = r + j - e by omega, Nat.cast_sub (by omega), hp] at hh
    simp only [getElem_cons_succ, getElem_append_left hk] at hh
    exact ha (by rw [← hf, hh]; exact getElem_mem hk)
theorem leading_free_anchor (r r' : ℕ) (A A' B B' : List Sym) (hr : r < n) (hr' : r' < n) (he : (sym x).rotate r = .free :: (A ++ .free :: B)) (he' : (sym x).rotate r' = .free :: (A' ++ .free :: B')) (ha : .free ∉ A) (ha' : .free ∉ A') (j j' : ℕ) (hj : j ≤ A.length) (hj' : j' ≤ A'.length) (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) : r = r' ∧ A = A' ∧ B = B' := by
  have hje := prevFree_unique x p j j' (prevFree_leading x p r j A B he ha hj hp)
    (prevFree_leading x p r' j' A' B' he' ha' hj' hp')
  subst hje
  obtain rfl := cast_cancel hr hr' (hp.trans hp'.symm)
  exact ⟨rfl, delimiter_unique A A' B B' ha ha' (by simpa using he.symm.trans he')⟩
theorem hill_prefix_unique (u u' : List Bool) (t t' : List Sym) (hu : IsDyck u) (hu' : IsDyck u') (he : .one :: (dk u ++ .zero :: t) = .one :: (dk u' ++ .zero :: t')) : u = u' ∧ t = t' := by
  have hb : u ++ false :: readBits t = u' ++ false :: readBits t' := by simpa using congrArg readBits he
  have hl1 := dyck_boundary_length u u' (readBits t) (false :: readBits t') hu.1 hu' hb
  have hl2 := dyck_boundary_length u' u (readBits t') (false :: readBits t) hu'.1 hu hb.symm
  obtain rfl : u = u' := by simpa [show u.length = u'.length by omega] using congrArg (take u.length) hb
  exact ⟨rfl, by simpa using he⟩
theorem donor_anchor (r r' a a' : ℕ) (B B' : List Sym) (hr : r < n) (hr' : r' < n) (ha : 1 ≤ a) (ha' : 1 ≤ a') (he : (sym y).rotate r = .free :: (dk (bb (a-1)) ++ .free :: B)) (he' : (sym y).rotate r' = .free :: (dk (bb (a'-1)) ++ .free :: B')) (j j' : ℕ) (hj : j ≤ 2 * (a-1)) (hj' : j' ≤ 2 * (a'-1)) (hp : ((r+j : ℕ) : Fin n) = p) (hp' : ((r'+j' : ℕ) : Fin n) = p) : r = r' ∧ a = a' ∧ B = B' := by
  obtain ⟨hrr, hA, hB⟩ := leading_free_anchor y p r r' _ _ B B' hr hr' he he'
    (free_not_mem_dk _) (free_not_mem_dk _) j j'
    (by simpa [dk, bb, two_mul] using hj) (by simpa [dk, bb, two_mul] using hj') hp hp'
  have hh := congrArg length hA
  simp [dk, bb] at hh
  exact ⟨hrr, by omega, hB⟩
theorem hit_sub (p : Fin n) (r j d : ℕ) (hd : d ≤ j) (hp : ((r+j : ℕ) : Fin n) = p) : ((r+(j-d) : ℕ) : Fin n) = p - (d : Fin n) := by
  rw [← hp, Nat.cast_add, Nat.cast_add, Nat.cast_sub hd]
  ring
theorem donor_hits {r r' a a' lo hi lo' hi' d : ℕ} {B B' : List Sym} (hr : r < n) (hr' : r' < n) (ha : 1 ≤ a) (ha' : 1 ≤ a') (he : (sym y).rotate r = .free :: (dk (bb (a-1)) ++ .free :: B)) (he' : (sym y).rotate r' = .free :: (dk (bb (a'-1)) ++ .free :: B')) (hp : hits p r lo hi) (hp' : hits p r' lo' hi') (hd : d ≤ lo) (hd' : d ≤ lo') (hu : hi ≤ 2*(a-1)+d+1) (hu' : hi' ≤ 2*(a'-1)+d+1) : r = r' ∧ a = a' ∧ B = B' := by
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  exact donor_anchor y (p-d) r r' a a' B B' hr hr' ha ha' he he'
    (j-d) (j'-d) (by omega) (by omega)
    (hit_sub p r j d (by omega) hp) (hit_sub p r' j' d (by omega) hp')
theorem var3_tail_unique (v v' : Bool) (t t' : List Sym) (he : var3 v ++ t = var3 v' ++ t') : t = t' := by
  cases v <;> cases v' <;> simpa [var3] using he
theorem rule_inj_two (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n)) (h : Rel 2 v p x y) (h' : Rel 2 v' p x' y) : x = x' := by
  obtain ⟨r, a, t, ⟨hr, ha, hs, hp, -⟩, hy⟩ := h
  obtain ⟨r', a', t', ⟨hr', ha', hs', hp', -⟩, hy'⟩ := h'
  obtain ⟨rfl, rfl, ht⟩ := donor_hits y p (d := 1) hr hr' ha ha'
    (by simpa [img2, dk_bb] using hy) (by simpa [img2, dk_bb] using hy')
    hp hp' (by omega) (by omega) (by omega) (by omega)
  obtain rfl := var3_tail_unique v v' t t' ht
  exact equal_images_of_rotation x x' r _ hs hs'
theorem rule_inj_three (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n)) (h : Rel 3 v p x y) (h' : Rel 3 v' p x' y) : x = x' := by
  obtain ⟨r, a, c, w, t, ⟨hr, ha, hs, hp, -, -, -, hw⟩, hy⟩ := h
  obtain ⟨r', a', c', w', t', ⟨hr', ha', hs', hp', -, -, -, hw'⟩, hy'⟩ := h'
  obtain ⟨rfl, rfl, ht⟩ := donor_hits y p (d := 1) hr hr' ha ha'
    (by simpa [img3, dk_bb] using hy) (by simpa [img3, dk_bb] using hy')
    hp hp' (by omega) (by omega) (by omega) (by omega)
  obtain ⟨rfl, hwt⟩ := free_run_unique c c' _ _ rfl rfl ht
  obtain ⟨rfl, rfl⟩ := hill_prefix_unique w w' t t' hw.1 hw'.1 hwt
  exact equal_images_of_rotation x x' r _ hs hs'
theorem rule_inj_four (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n)) (h : Rel 4 v p x y) (h' : Rel 4 v' p x' y) : x = x' := by
  obtain ⟨r, a, c, t, ⟨hr, ha, hs, hp, -⟩, hy⟩ := h
  obtain ⟨r', a', c', t', ⟨hr', ha', hs', hp', -⟩, hy'⟩ := h'
  obtain ⟨rfl, rfl, ht⟩ := donor_hits y p (d := 0) hr hr' ha ha'
    (by simpa [img4, dk_bb] using hy) (by simpa [img4, dk_bb] using hy')
    hp hp' (by omega) (by omega) (by omega) (by omega)
  apply equal_images_of_rotation x x' r _ hs
  simpa [hs', ← var3_tail_unique v v' _ _ ht]
theorem rotate_after_prefix (r : ℕ) (A B : List Sym) (he : (sym x).rotate r = A ++ B) : (sym x).rotate ((r + A.length) % n) = B ++ A := by
  have hm := rotate_mod (sym x) (r + A.length)
  rw [sym_length] at hm
  rw [hm, ← rotate_rotate, he, rotate_append_length_eq]
theorem fin_cast_mod (z : ℕ) : ((z % n : ℕ) : Fin n) = (z : Fin n) := by
  ext; simp
theorem dk_length (u : List Bool) : (dk u).length = u.length := by simp [dk]
private theorem five_rot (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat5 p x r u a c w t) (hy : (sym y).rotate r = img5 u a c w t) :
    ∃ q < n, ∃ j ≤ 2 * (a - 1), ((q + j : ℕ) : Fin n) = p ∧
      (sym y).rotate q = .free :: (dk (bb (a-1)) ++ .free :: (F c ++ .one :: (dk w ++ .zero :: (t ++ dk u)))) ∧
      (sym x).rotate q = dk (bb a) ++ F c ++ .free :: (dk w ++ .free :: (t ++ dk u)) := by
  obtain ⟨-, -, ha, hs, ⟨j, hj0, hj, hp⟩, -⟩ := hx
  refine ⟨(r + u.length) % n, Nat.mod_lt _ (Nat.pos_of_neZero n), j - u.length, by omega, ?_, ?_, ?_⟩
  · rw [← hp]; simp only [Nat.cast_add, fin_cast_mod]; rw [Nat.cast_sub hj0]; ring
  · have hh := rotate_after_prefix y r (dk u) _ (by simpa only [img5, append_assoc] using hy)
    simpa [dk_bb, dk_length, append_assoc] using hh
  · have hh := rotate_after_prefix x r (dk u) _ (by simpa only [append_assoc] using hs)
    simpa [dk_bb_pos a ha, dk_length, append_assoc] using hh
theorem rule_inj_five (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n)) (h : Rel 5 v p x y) (h' : Rel 5 v' p x' y) : x = x' := by
  obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
  obtain ⟨r', u', a', c', w', t', hx', hy'⟩ := h'
  obtain ⟨q, hq, j, hj, hp, hS, hX⟩ := five_rot x y p r u a c w t hx hy
  obtain ⟨q', hq', j', hj', hp', hS', hX'⟩ := five_rot x' y p r' u' a' c' w' t' hx' hy'
  obtain ⟨rfl, rfl, hB⟩ := donor_anchor y p q q' a a' _ _ hq hq' hx.2.2.1 hx'.2.2.1 hS hS' j j' hj hj' hp hp'
  obtain ⟨rfl, hwt⟩ := free_run_unique c c' _ _ rfl rfl hB
  obtain ⟨rfl, hTT⟩ := hill_prefix_unique w w' _ _ hx.2.2.2.2.2.1.1 hx'.2.2.2.2.2.1.1 hwt
  exact equal_images_of_rotation x x' q _ hX (by rw [hX', hTT])
theorem rule_inj_six (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n)) (h : Rel 6 v p x y) (h' : Rel 6 v' p x' y) : x = x' := by
  obtain ⟨r, b, w, t, ⟨hr, hb, hs, hp, hw, -⟩, hy⟩ := h
  obtain ⟨r', b', w', t', ⟨hr', hb', hs', hp', hw', -⟩, hy'⟩ := h'
  obtain ⟨rfl, rfl, hB⟩ := donor_hits y p (d := 2) hr hr' hb hb'
    (by simpa [img6, dk_bb] using hy) (by simpa [img6, dk_bb] using hy')
    hp hp' (by omega) (by omega) (by omega) (by omega)
  obtain ⟨rfl, rfl⟩ := hill_prefix_unique w w' t t' hw.1 hw'.1 (by simpa using hB)
  exact equal_images_of_rotation x x' r _ hs hs'
theorem one_run_unique (m m' : ℕ) (X Y : List Sym) (he : O m ++ .zero :: X = O m' ++ .zero :: Y) : m = m' ∧ X = Y := by
  induction m generalizing m' <;> cases m' <;> simp_all [O, replicate_succ]
  all_goals exact (‹∀ m', _› _ he).imp (by omega) id
theorem mountain_run_unique (b b' : ℕ) (T T' : List Sym) (hb : 0 < b) (hb' : 0 < b') (he : dk (bb b) ++ T = dk (bb b') ++ T') : b = b' ∧ T = T' := by
  have hz (b : ℕ) (hb : 0 < b) : Z b = .zero :: Z (b-1) := by cases b; omega; rfl
  have hh : O b ++ .zero :: (Z (b-1) ++ T) = O b' ++ .zero :: (Z (b'-1) ++ T') := by
    simpa only [dk_bb, hz b hb, hz b' hb', append_assoc, cons_append] using he
  obtain ⟨rfl, htt⟩ := one_run_unique b b' _ _ hh
  exact ⟨rfl, append_cancel_left htt⟩
theorem rule_inj_seven (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n) (h : Rel 7 v p x y) (h' : Rel 7 v' p x' y) : x = x' := by
  obtain ⟨r, c, b, e, w, t, ⟨hr, hs, hp, hw, hv, rfl, -⟩, hy⟩ := h
  obtain ⟨r', c', b', e', w', t', ⟨hr', hs', hp', hw', hv', rfl, -⟩, hy'⟩ := h'
  obtain rfl := rotation_of_single_hit p r r' 0 hr hr' hp hp'
  have hb := vv2_pos x (by omega) hv
  have hb' := vv2_pos x' (by omega) hv'
  have hhead (a : ℕ) (ha : 0 < a) (T : List Sym) : (dk (bb a) ++ T).head? = some .one := by
    simp [head?_append, dk_head_one _ ⟨dyck_bb a, by simp; omega⟩]
  obtain ⟨hcc, hM⟩ := free_run_unique (c+1) (c'+1) (dk (bb (vv x 2)) ++ (F e ++ .one :: (dk w ++ .zero :: t)))
    (dk (bb (vv x' 2)) ++ (F e' ++ .one :: (dk w' ++ .zero :: t'))) (hhead _ hb _) (hhead _ hb' _)
    (by simpa [img7, F, replicate_succ', dk_bb] using hy.symm.trans hy')
  obtain ⟨hbb, hE⟩ := mountain_run_unique _ _ _ _ hb hb' hM
  obtain ⟨rfl, hW⟩ := free_run_unique e e' _ _ rfl rfl hE
  obtain ⟨rfl, rfl⟩ := hill_prefix_unique w w' t t' hw.1 hw'.1 hW
  obtain rfl : c = c' := by omega
  exact equal_images_of_rotation x x' r _ hs (by rw [hs', ← hbb])
theorem EndsF_F (e : ℕ) : EndsF (F e) := by
  cases e; exacts [Or.inl rfl, Or.inr (by simp [F, getLast?_replicate])]
theorem eight_image_cut (r : ℕ) (u : List Bool) (c b e : ℕ) (hy : (sym y).rotate r = img8 u c b e) (hp : hits p r u.length (u.length+1)) : ∃ q, q < n ∧
      (sym y).rotate q = dk ((true :: (u ++ [true, false, false]))) ++ .free :: (F c ++ dk (bb (b-1)) ++ .free :: F e) ∧
      ((q + (u.length+1) : ℕ) : Fin n) = p := by
  let A := dk u ++ [.one, .zero, .zero] ++ F c ++ [.free] ++ O (b-1) ++ Z (b-1) ++ [.free] ++ F e
  have hA : (sym y).rotate r = A ++ [.one] := hy
  have hlen : A.length + 1 = n := by
    have hh := congrArg length hA
    simpa using hh.symm
  let q := (r + A.length) % n
  refine ⟨q, Nat.mod_lt _ (Nat.pos_of_neZero n), ?_, ?_⟩
  · have hh := rotate_after_prefix y r A [.one] hA
    simpa only [q, A, dk_cons, dk_append, dk_nil, dk_bb, ite_true, Bool.false_eq_true, ite_false, append_assoc,
      singleton_append, cons_append, nil_append, F_cons_append] using hh
  · obtain ⟨j, hj0, hj1, rfl⟩ := hp
    obtain rfl : j = u.length := by omega
    have hz : ((A.length : ℕ) : Fin n) + 1 = 0 := by rw [← Nat.cast_add_one, hlen]; simp
    simp only [q, Nat.cast_add, fin_cast_mod, Nat.cast_one]
    linear_combination hz
theorem rule_inj_eight (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n)) (h : Rel 8 v p x y) (h' : Rel 8 v' p x' y) : x = x' := by
  obtain ⟨r, u, c, b, e, ⟨hr, -, hb, hs, hp, -, -, hbc⟩, hy⟩ := h
  obtain ⟨r', u', c', b', e', ⟨hr', -, hb', hs', hp', -, -, hbc'⟩, hy'⟩ := h'
  obtain ⟨q, hq, hS, hpq⟩ := eight_image_cut y p r u c b e hy hp
  obtain ⟨q', hq', hS', hpq'⟩ := eight_image_cut y p r' u' c' b' e' hy' hp'
  have hl := last_free_of_EndsF (dk (true :: (u ++ [true, false, false])) ++ [.free] ++ F c ++ dk (bb (b-1))) (F e) (EndsF_F e)
  have hl' := last_free_of_EndsF (dk (true :: (u' ++ [true, false, false])) ++ [.free] ++ F c' ++ dk (bb (b'-1))) (F e') (EndsF_F e')
  simp only [append_assoc, singleton_append, cons_append, nil_append] at hl hl' hS hS'
  obtain rfl := dk_anchor y p q q' _ _ _ _ hq hq' hS hS' hl hl' (u.length+1) (u'.length+1) (by simp) (by simp) hpq hpq'
  obtain ⟨hD, hB⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) (hS.symm.trans hS')
  obtain rfl : u = u' := by simpa using dk_injective hD
  obtain rfl := rotation_of_single_hit p r r' u.length hr hr' hp hp'
  obtain rfl : b = b' := by
    have hh := congrArg (count .one) hB
    simp [dk_bb, O, Z, F, count_replicate] at hh
    omega
  obtain rfl : c = c' := by
    by_cases hb2 : 2 ≤ b
    · have hdp : Dp (bb (b-1)) := ⟨dyck_bb _, by simp; omega⟩
      exact (free_run_unique c c' _ _ (by simp [head?_append, dk_head_one _ hdp])
        (by simp [head?_append, dk_head_one _ hdp]) hB).1
    · omega
  obtain rfl : e = e' := by simpa [F] using congrArg length hB
  exact equal_images_of_rotation x x' r _ hs hs'
theorem rule_inj_nine (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n)) (h : Rel 9 v p x y) (h' : Rel 9 v' p x' y) : x = x' := by
  obtain ⟨r, u, c, e, ⟨hr, hu, hs, ⟨j, hj0, hj1, hj⟩, -⟩, hy⟩ := h
  obtain ⟨r', u', c', e', ⟨hr', hu', hs', ⟨j', hj0', hj1', hj'⟩, -⟩, hy'⟩ := h'
  have hS : (sym y).rotate r = dk u ++ .free :: .free :: (F c ++ .one :: .zero :: .free :: .one :: .zero :: (F e ++ [.free])) := by
    simpa [img9] using hy
  have hS' : (sym y).rotate r' = dk u' ++ .free :: .free :: (F c' ++ .one :: .zero :: .free :: .one :: .zero :: (F e' ++ [.free])) := by
    simpa [img9] using hy'
  have := length_pos_iff.mpr hu.2
  have := length_pos_iff.mpr hu'.2
  obtain rfl : j = u.length := by omega
  obtain rfl : j' = u'.length := by omega
  obtain rfl := dk_anchor y (p - 1) r r' u u' _ _ hr hr' hS hS' (by rw [← hS, hy, img9, getLast?_concat])
    (by rw [← hS', hy', img9, getLast?_concat]) (u.length - 1) (u'.length - 1) (by simp; omega) (by simp; omega)
    (by rw [← hj, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ u.length)]; push_cast; ring)
    (by rw [← hj', Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ u'.length)]; push_cast; ring)
  obtain ⟨hU, hB⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) (hS.symm.trans hS')
  obtain rfl := dk_injective hU
  obtain ⟨rfl, het⟩ := free_run_unique c c' _ _ rfl rfl (cons.inj hB).2
  obtain rfl : e = e' := by simpa [F] using congrArg length het
  exact equal_images_of_rotation x x' r _ hs hs'
theorem rule_inj (i : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n) (h : Rel i v p x y) (h' : Rel i v' p x' y) : x = x' := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp only [Rel] at h h'
  exacts [rule_inj_one v v' p x x' y hn hn' h h', rule_inj_two v v' p x x' y h h', rule_inj_three v v' p x x' y h h',
    rule_inj_four v v' p x x' y h h', rule_inj_five v v' p x x' y h h', rule_inj_six v v' p x x' y h h',
    rule_inj_seven v v' p x x' y hn hn' h h', rule_inj_eight v v' p x x' y h h', rule_inj_nine v v' p x x' y h h']
end MMN.Rules
