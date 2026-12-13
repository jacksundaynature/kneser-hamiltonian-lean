import MMNRulesBackAnchor
import MMNRulesPart24

/-! Maximal free runs and the Dyck blocks following them. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem free_run_unique (m m' : ℕ) (X Y : List Sym)
    (hX : X.head? = some .one) (hY : Y.head? = some .one)
    (he : F m ++ X = F m' ++ Y) : m = m' ∧ X = Y := by
  induction m generalizing m' with
  | zero =>
    cases m' with
    | zero => simpa [F] using he
    | succ m' =>
      have hh := congrArg List.head? he
      simp [F, List.replicate_succ, hX] at hh
  | succ m ih =>
    cases m' with
    | zero =>
      have hh := congrArg List.head? he
      simp [F, List.replicate_succ, hY] at hh
    | succ m' =>
      have hh : F m ++ X = F m' ++ Y := by simpa [F, List.replicate_succ] using he
      obtain ⟨hm, hxy⟩ := ih m' hh
      exact ⟨by omega, hxy⟩

theorem dk_head_one (w : List Bool) (hw : Dp w) : (dk w).head? = some .one := by
  obtain ⟨m, he⟩ := hw.1.shape hw.2
  simp [he, dk]

theorem dk_injective : Function.Injective dk := by
  intro u v he
  simpa only [readBits_dk] using congrArg readBits he

theorem free_dyck_tail_unique (c c' : ℕ) (w w' : List Bool) (t t' : List Sym)
    (hw : Dp w) (hw' : Dp w')
    (he : F c ++ [.free] ++ dk w ++ [.free] ++ t = F c' ++ [.free] ++ dk w' ++ [.free] ++ t') :
    c = c' ∧ w = w' ∧ t = t' := by
  have hhead (D : List Bool) (hD : Dp D) (R : List Sym) :
      (dk D ++ .free :: R).head? = some .one := by
    rw [List.head?_append, dk_head_one D hD]; rfl
  have hh : F (c + 1) ++ (dk w ++ .free :: t) = F (c' + 1) ++ (dk w' ++ .free :: t') := by
    simpa only [F, List.replicate_succ', List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using he
  obtain ⟨hc, hr⟩ := free_run_unique (c + 1) (c' + 1) _ _ (hhead w hw t) (hhead w' hw' t') hh
  obtain ⟨hd, ht⟩ := delimiter_unique (dk w) (dk w') t t' (free_not_mem_dk w) (free_not_mem_dk w') hr
  exact ⟨by omega, dk_injective hd, ht⟩

theorem mountain_anchor (x : Finset (Fin n)) (p : Fin n) (r r' a : ℕ) (B B' : List Sym)
    (hr : r < n) (hr' : r' < n)
    (he : (sym x).rotate r = dk (bb a) ++ .free :: B)
    (he' : (sym x).rotate r' = dk (bb a) ++ .free :: B')
    (j j' : ℕ) (hj : j < 2 * a) (hj' : j' < 2 * a)
    (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) : r = r' := by
  apply anchor_fixed_length x p r r' (dk (bb a)) (dk (bb a)) B B' hr hr' he he'
    (free_not_mem_dk _) (free_not_mem_dk _) rfl j j' _ _ hp hp'
  · simpa [dk, bb, two_mul] using hj
  · simpa [dk, bb, two_mul] using hj'

theorem dk_anchor (x : Finset (Fin n)) (p : Fin n) (r r' : ℕ)
    (D D' : List Bool) (B B' : List Sym) (hr : r < n) (hr' : r' < n)
    (he : (sym x).rotate r = dk D ++ .free :: B)
    (he' : (sym x).rotate r' = dk D' ++ .free :: B')
    (hlast : (dk D ++ .free :: B).getLast? = some .free)
    (hlast' : (dk D' ++ .free :: B').getLast? = some .free)
    (j j' : ℕ) (hj : j < D.length) (hj' : j' < D'.length)
    (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) : r = r' := by
  exact anchor_last_free x p r r' (dk D) (dk D') B B' hr hr' he he'
    (free_not_mem_dk _) (free_not_mem_dk _) hlast hlast' j j'
    (by simpa [dk] using hj) (by simpa [dk] using hj') hp hp'

theorem equal_images_of_rotation (y y' : Finset (Fin n)) (r : ℕ)
    (L : List Sym) (hy : (sym y).rotate r = L) (hy' : (sym y').rotate r = L) : y = y' := by
  apply sym_injective
  exact List.rotate_injective r (hy.trans hy'.symm)

end MMN.Rules
