import MMNRulesUnique234
import MMNRulesThird

/-! Uniqueness for the rules with a fixed marked offset. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem rotation_of_single_hit (p : Fin n) (r r' j : ℕ) (hr : r < n) (hr' : r' < n)
    (hp : hits p r j (j + 1)) (hp' : hits p r' j (j + 1)) : r = r' := by
  obtain ⟨s, hs0, hs1, hs⟩ := hp
  obtain ⟨s', hs0', hs1', hs'⟩ := hp'
  have hsj : s = j := by omega
  have hsj' : s' = j := by omega
  have hh : (r : Fin n) = (r' : Fin n) := by
    apply add_right_cancel (b := (j : Fin n))
    simpa only [hsj, hsj', Nat.cast_add] using hs.trans hs'.symm
  have hv := congrArg Fin.val hh
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using hv

theorem rule_unique_six (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 6 v p x y) (h' : Rel 6 v p x y') : y = y' := by
  obtain ⟨r, b, w, t, hx, hy⟩ := h
  obtain ⟨r', b', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, hb, hs, hp, hw, htf, hv, hbv⟩ := hx
  obtain ⟨hr', hb', hs', hp', hw', htf', hv', hbv'⟩ := hx'
  have hbb : b' = b := hbv'.trans hbv.symm
  clear hbv'
  subst b'
  have hrr := rotation_of_single_hit p r r' (2 * b) hr hr' hp hp'
  subst r'
  have he : dk w ++ .free :: t = dk w' ++ .free :: t' := by
    have hh := hs.symm.trans hs'
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hh
    simpa only [List.cons.injEq, true_and, List.append_cancel_left_eq] using hh
  obtain ⟨hww, htt⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) he
  have hwwe := dk_injective hww
  subst w'; subst t'
  exact equal_images_of_rotation y y' r _ hy hy'

theorem rule_unique_seven (v : Bool) (p : Fin n) (x y y' : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (h : Rel 7 v p x y) (h' : Rel 7 v p x y') : y = y' := by
  obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
  obtain ⟨r', c', b', e', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, hs, hp, hw, hv, hbv, rest⟩ := hx
  obtain ⟨hr', hs', hp', hw', hv', hbv', rest'⟩ := hx'
  have hbb : b' = b := hbv'.trans hbv.symm
  clear hbv'
  subst b'
  have hrr := rotation_of_single_hit p r r' 0 hr hr' hp hp'
  subst r'
  have hbpos : 0 < b := by rw [hbv]; exact vv2_pos x (by omega) hv
  have hbd : Dp (bb b) := ⟨dyck_bb b, by simpa only [ne_eq, bb_eq_nil] using Nat.ne_of_gt hbpos⟩
  have hhead (D : List Bool) (hD : Dp D) (T : List Sym) : (dk D ++ T).head? = some .one := by
    rw [List.head?_append, dk_head_one D hD]; rfl
  have he : F (c + 1) ++ (dk (bb b) ++ F (e + 1) ++ dk w ++ .free :: t) =
      F (c' + 1) ++ (dk (bb b) ++ F (e' + 1) ++ dk w' ++ .free :: t') := by
    have hh := hs.symm.trans hs'
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hh
    simpa only [F, List.replicate_succ', dk_bb, List.append_assoc, List.cons_append, List.nil_append] using hh
  obtain ⟨hcc, hh⟩ := free_run_unique (c + 1) (c' + 1) _ _
    (by simpa only [List.append_assoc] using hhead (bb b) hbd (F (e + 1) ++ dk w ++ .free :: t))
    (by simpa only [List.append_assoc] using hhead (bb b) hbd (F (e' + 1) ++ dk w' ++ .free :: t')) he
  have hc : c = c' := by omega
  have he2 : F (e + 1) ++ (dk w ++ .free :: t) = F (e' + 1) ++ (dk w' ++ .free :: t') := by
    apply List.append_cancel_left (as := dk (bb b))
    simpa only [List.append_assoc] using hh
  obtain ⟨hee, hh2⟩ := free_run_unique (e + 1) (e' + 1) _ _ (hhead w hw _) (hhead w' hw' _) he2
  have hee' : e = e' := by omega
  obtain ⟨hww, htt⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) hh2
  have hwwe := dk_injective hww
  subst c'; subst e'; subst w'; subst t'
  exact equal_images_of_rotation y y' r _ hy hy'

end MMN.Rules
