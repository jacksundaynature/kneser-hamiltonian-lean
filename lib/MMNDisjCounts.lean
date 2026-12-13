import MMNDisjBasic
import MMNTop

/-! First-deletion bounds for the domain and image rules. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- Two displayed nonempty Dyck summands give at least two gliders. -/
theorem nu_two_summands (x : Finset (Fin n)) (w : List Bool) (hw : Dp w)
    (a : ℕ) (ha : 1 ≤ a) (R : List Sym)
    (hQ : ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s (bb a) + SQ s R) :
    2 ≤ nuV x := by
  have h0 := hQ 0
  have h1 := hQ 1
  have hw' := bq_first_drop w hw
  have hm := SQ_step_le 0 R
  simp only [Nat.zero_add] at hm
  simp only [bq_bb, Nat.sub_zero] at h0 h1
  change 2 ≤ Q 0 (MMN.word x) - Q 1 (MMN.word x)
  omega

theorem nu_pat3 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (r a c : ℕ) (w : List Bool) (t : List Sym) (h : pat3 p x r a c w t) : 2 ≤ nuV x := by
  have hs := (source3 p x hn r a c w t h).2
  obtain ⟨_,ha,_,_,_,_,_,hw⟩ := h
  exact nu_two_summands x w hw a ha t hs

theorem nu_pat5_bounds (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym)
    (h : pat5 p x r u a c w t) : 2 ≤ nuV x ∧ (u ≠ [] → 3 ≤ nuV x) := by
  have hs := (source5 p x hn r u a c w t h).2
  obtain ⟨_,hu,ha,_,_,hw,_⟩ := h
  have h0 := hs 0
  have h1 := hs 1
  have hw' := bq_first_drop w hw
  have hm := SQ_step_le 0 t
  have hu' := bq_step_le 0 u
  simp only [Nat.zero_add] at hu'
  simp only [Nat.zero_add] at hm
  simp only [bq_bb, Nat.sub_zero] at h0 h1
  change 2 ≤ Q 0 (MMN.word x) - Q 1 (MMN.word x) ∧
    (u ≠ [] → 3 ≤ Q 0 (MMN.word x) - Q 1 (MMN.word x))
  constructor
  · omega
  · intro hne
    have := bq_first_drop u ⟨hu,hne⟩
    omega

theorem domain_nu (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h : Pat i p x) : 2 ≤ nuV x := by
  obtain ⟨hil,hiu⟩ := pat_index i p x h
  interval_cases i
  · obtain ⟨r,u,h⟩ := h
    have h0 := Q_pat1 p x hn r u h 0
    have h1 := Q_pat1 p x hn r u h 1
    have hu := bq_first_drop u h.2.1
    simp only [ite_true, ite_false, Nat.one_ne_zero] at h0 h1
    change 2 ≤ Q 0 (MMN.word x) - Q 1 (MMN.word x)
    omega
  · obtain ⟨r,a,t,_,_,_,_,h,_⟩ := h; exact h
  · obtain ⟨r,a,c,w,t,h⟩ := h; exact nu_pat3 p x hn r a c w t h
  · obtain ⟨r,a,c,t,_,_,_,_,h,_⟩ := h; exact h
  · obtain ⟨r,u,a,c,w,t,h⟩ := h; exact (nu_pat5_bounds p x hn r u a c w t h).1
  · obtain ⟨r,b,w,t,_,_,_,_,_,_,hv,_⟩ := h; have := hv.1; omega
  · obtain ⟨r,c,b,e,w,t,_,_,_,_,hv,_⟩ := h; have := hv.1; omega
  · obtain ⟨r,u,c,b,e,_,_,_,_,_,hv,_⟩ := h; have := hv.1; omega
  · obtain ⟨r,u,c,e,_,_,_,_,hv,_⟩ := h; omega

/-- Editing one donor can lower the first deletion count by at most one. -/
theorem nu_edit_bound (x y : Finset (Fin n)) (A B : ℕ)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ A then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ B then 1 else 0)) : nuV x ≤ nuV y + 1 := by
  have h0 := hQ 0
  have h1 := hQ 1
  simp only [Nat.zero_le, ite_true] at h0
  change Q 0 (MMN.word x) - Q 1 (MMN.word x) ≤
    Q 0 (MMN.word y) - Q 1 (MMN.word y) + 1
  split_ifs at h1 <;> omega

theorem nu_edit_eq (x y : Finset (Fin n)) (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ A then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ B then 1 else 0)) : nuV y = nuV x := by
  have h0 := hQ 0
  have h1 := hQ 1
  simp only [Nat.zero_le, hA, hB, ite_true] at h0 h1
  change Q 0 (MMN.word y) - Q 1 (MMN.word y) = Q 0 (MMN.word x) - Q 1 (MMN.word x)
  omega

/-- Only rules 1 and 5 can have a single-glider image. -/
theorem single_image_rule (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (h : MMN.Rules.Rel i v p x y) (hy1 : nuV y = 1) :
    i = 1 ∨ i = 5 := by
  have hp := rel_pat i v p x y h
  obtain ⟨hil,hiu⟩ := pat_index i p x hp
  have hnx := domain_nu i p x hn hp
  have hc := rule_card i v p x y hn h
  have hlen (z : Finset (Fin n)) : (psiX z).length = nuV z := by simp [psiX,psi,Vl,nuV]
  interval_cases i
  · exact Or.inl rfl
  · obtain ⟨r,a,t,hx,hy⟩ := h
    have hs := Q_mountain_split x y (by omega) r a t v hx.2.1
      (by simpa [dk_bb_pos a hx.2.1, F, List.append_assoc] using hx.2.2.1)
      (by simpa [img2, dk_bb, List.append_assoc] using hy)
    have h0 := hs 0
    have h1 := hs 1
    have ha := hx.2.1
    have heven := hx.2.2.2.2.2.2
    simp only [Nat.zero_le, ite_true, show ¬ (1:ℕ) ≤ 0 by omega, ite_false] at h0 h1
    change Q 0 (MMN.word y) - Q 1 (MMN.word y) = 1 at hy1
    change 2 ≤ Q 0 (MMN.word x) - Q 1 (MMN.word x) at hnx
    split_ifs at h1 <;> omega
  · obtain ⟨r,a,c,w,t,hx,hy⟩ := h
    have hs := Q_rule3 p x y hn r a c w t hx hy
    obtain ⟨_,ha,_,_,_,heven,_,hw⟩ := hx
    have he := nu_edit_eq x y (a-1) (hgt w) (by omega) (height_pos w hw) hs
    omega
  · obtain ⟨r,a,c,t,hx,hy⟩ := h
    have hs := Q_mountain_split x y (by omega) r a (F c ++ t) v hx.2.1
      (by simpa [dk_bb_pos a hx.2.1, F, List.append_assoc] using hx.2.2.1)
      (by simpa [img4, dk_bb, List.append_assoc] using hy)
    have h0 := hs 0
    have h1 := hs 1
    simp only [Nat.zero_le, ite_true, show ¬ (1:ℕ) ≤ 0 by omega, ite_false] at h0 h1
    change Q 0 (MMN.word y) - Q 1 (MMN.word y) = 1 at hy1
    change 2 ≤ Q 0 (MMN.word x) - Q 1 (MMN.word x) at hnx
    split_ifs at h1 <;> omega
  · exact Or.inr rfl
  · obtain ⟨r,b,w,t,hx,hy⟩ := h
    have hh := nu_edit_bound x y _ _ (Q_rule6 p x y hn r b w t hx hy)
    obtain ⟨_,_,_,_,_,_,hv,_⟩ := hx
    have := hv.1
    omega
  · obtain ⟨r,c,b,e,w,t,hx,hy⟩ := h
    have hh := nu_edit_bound x y _ _ (Q_rule7 p x y hn r c b e w t hx hy)
    obtain ⟨_,_,_,_,hv,_⟩ := hx
    have := hv.1
    omega
  · obtain ⟨r,u,c,b,e,hx,hy⟩ := h
    have hh := nu_edit_bound x y _ _ (Q_rule8 p x y hn r u c b e hx hy)
    obtain ⟨_,_,_,_,_,hv,_⟩ := hx
    have := hv.1
    omega
  · have h' : MMN.Rules.Rel 9 false p x y := h
    have he := congrArg List.length (part9 p x y hn h')
    rw [hlen,hlen] at he
    omega

/-- A single-glider image of rule 5 has no left Dyck prefix and donor size one. -/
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
    have he := nu_edit_eq x y (a-1) (hgt w) (by omega) (height_pos w hw) hs
    omega
  refine ⟨ha1, ?_⟩
  by_contra hu
  have := hb.2 hu
  omega

end MMN.Disj
