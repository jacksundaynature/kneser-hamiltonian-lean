import MMNRulesInverseParsing
import MMNRulesUnique67

/-! The leading free run, the mountain, and the receiving hill determine rule 7 backwards. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem one_run_unique (m m' : ℕ) (X Y : List Sym)
    (he : O m ++ Sym.zero :: X = O m' ++ Sym.zero :: Y) : m = m' ∧ X = Y := by
  induction m generalizing m' with
  | zero =>
    cases m' with
    | zero => simpa [O] using he
    | succ m' => simp [O, List.replicate_succ] at he
  | succ m ih =>
    cases m' with
    | zero => simp [O, List.replicate_succ] at he
    | succ m' =>
      have hh : O m ++ Sym.zero :: X = O m' ++ Sym.zero :: Y := by simpa [O, List.replicate_succ] using he
      obtain ⟨hm, hxy⟩ := ih m' hh
      exact ⟨by omega, hxy⟩

theorem mountain_run_unique (b b' : ℕ) (T T' : List Sym) (hb : 0 < b) (hb' : 0 < b')
    (he : dk (bb b) ++ T = dk (bb b') ++ T') : b = b' ∧ T = T' := by
  have hz : Z b = Sym.zero :: Z (b-1) := by
    have hh : b = (b-1)+1 := by omega
    conv_lhs => rw [hh]
    simp only [Z, List.replicate_succ]
  have hz' : Z b' = Sym.zero :: Z (b'-1) := by
    have hh : b' = (b'-1)+1 := by omega
    conv_lhs => rw [hh]
    simp only [Z, List.replicate_succ]
  have hh : O b ++ Sym.zero :: (Z (b-1) ++ T) = O b' ++ Sym.zero :: (Z (b'-1) ++ T') := by
    simpa only [dk_bb, hz, hz', List.append_assoc, List.cons_append] using he
  obtain ⟨hbb, htt⟩ := one_run_unique b b' _ _ hh
  subst b'
  exact ⟨rfl, List.append_cancel_left htt⟩

theorem rule_inj_seven (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (h : Rel 7 v p x y) (h' : Rel 7 v' p x' y) : x = x' := by
  obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
  obtain ⟨r', c', b', e', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, hs, hp, hw, hv, hbv, rest⟩ := hx
  obtain ⟨hr', hs', hp', hw', hv', hbv', rest'⟩ := hx'
  have hrr := rotation_of_single_hit p r r' 0 hr hr' hp hp'
  subst r'
  have hb : 0 < b := by rw [hbv]; exact vv2_pos x (by omega) hv
  have hb' : 0 < b' := by rw [hbv']; exact vv2_pos x' (by omega) hv'
  have hhead (a : ℕ) (ha : 0 < a) (T : List Sym) : (dk (bb a) ++ T).head? = some Sym.one := by
    rw [List.head?_append, dk_head_one _ ⟨dyck_bb a, by simpa only [ne_eq, bb_eq_nil] using Nat.ne_of_gt ha⟩]
    rfl
  have he : F (c+1) ++ (dk (bb b) ++ F e ++ Sym.one :: (dk w ++ Sym.zero :: t)) =
      F (c'+1) ++ (dk (bb b') ++ F e' ++ Sym.one :: (dk w' ++ Sym.zero :: t')) := by
    have hh := hy.symm.trans hy'
    simp only [img7, List.cons_append, List.nil_append, List.cons.injEq, true_and] at hh
    simpa only [F, List.replicate_succ', dk_bb, List.append_assoc, List.cons_append, List.nil_append] using hh
  obtain ⟨hcc, hM⟩ := free_run_unique (c+1) (c'+1) _ _
    (by simpa only [List.append_assoc] using hhead b hb (F e ++ Sym.one :: (dk w ++ Sym.zero :: t)))
    (by simpa only [List.append_assoc] using hhead b' hb' (F e' ++ Sym.one :: (dk w' ++ Sym.zero :: t'))) he
  have hcc' : c = c' := by omega
  obtain ⟨hbb, hE⟩ := mountain_run_unique b b' _ _ hb hb' (by simpa only [List.append_assoc] using hM)
  obtain ⟨hee, hW⟩ := free_run_unique e e' _ _ rfl rfl hE
  obtain ⟨hww, htt⟩ := hill_prefix_unique w w' t t' hw.1 hw'.1 hW
  clear hbv'; subst b'; subst c'; subst e'; subst w'; subst t'
  exact equal_images_of_rotation x x' r _ hs hs'

end MMN.Rules
