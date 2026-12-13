import O23Gap

/-! # O2/O3, part R3: `mountain_data` (rules 2 and 4 on symbol strings) -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem mountain_data (x y y' : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r a : ℕ)
    (T : List Sym) (ha : 1 ≤ a) (hav : a = vv x 1) (hnu : 2 ≤ nuV x)
    (hcy : y.card = x.card) (hcy' : y'.card = x.card)
    (hs : (sym x).rotate r = dk (bb a) ++ [.free, .free, .free] ++ T)
    (hy : (sym y).rotate r = [.free] ++ dk (bb (a - 1)) ++ [.free] ++ var3 false ++ T)
    (hy' : (sym y').rotate r = [.free] ++ dk (bb (a - 1)) ++ [.free] ++ var3 true ++ T) :
    0 < x.card ∧ v1 y = 1 ∧ v1 y' = 1 ∧ psiX y' = psiX y ∧ 2 ≤ nuV y ∧ ∃ q, Rm y q ∧ S1 y y' q ∧
      (2 ≤ a → V23 y ∧ V23 y' ∧ (cnt1 y = 1 ∨
        (cnt1 y = 2 ∧ Rm y (q - 3) ∧ S1 y (sw (q - 3) y) (q - 3) ∧
          Train (sw (q - 3) y) (q - 2) ∧ cnt1 (sw (q - 3) y) = 2 ∧
          (sw (q - 3) y).card = x.card ∧ v1 (sw (q - 3) y) = 1 ∧ sw (q - 3) y ≠ y'))) := by
  have hx2 : 2 * x.card < n := by omega
  have hy2 : 2 * y.card < n := by omega
  have hgT : Good T := by
    have hh := good_tail x hx2 r (dk (bb a)) (.free :: .free :: T) (good_dk _ (dyck_bb a))
      (by simpa [List.append_assoc] using hs)
    simpa using hh
  set A : List Sym := [.free] ++ dk (bb (a - 1)) ++ [.free] with hA
  have hAl : A.length = 2 * a := by rw [hA]; simp [bb, dk]; omega
  have hyA : (sym y).rotate r = A ++ ([.one, .zero, .free] ++ T) := by
    rw [hy, hA]; simp [var3]
  have hyA' : (sym y').rotate r = A ++ ([.free, .one, .zero] ++ T) := by
    rw [hy', hA]; simp [var3]
  have hlen : A.length + 3 + T.length = n := by
    have := congrArg List.length hyA; simp at this; omega
  have hn5 : 5 ≤ n := by omega
  set q : Fin n := ((r + A.length : ℕ) : Fin n) with hq
  obtain ⟨y0, y1, y2, y2f⟩ : q ∈ y ∧ q + 1 ∉ y ∧ q + 2 ∉ y ∧ q + 2 ∉ fac y :=
    open_of_string y r A T hyA
  have hsw := sym_sw_at y hy2 hn5 r A T hyA
  have hy'eq : y' = sw q y := sym_injective (List.rotate_injective r (hyA'.trans hsw.symm))
  have B0y := (slow_open y hy2 q y0 y1 y2 y2f).2
  have hR : Rm y q := by
    refine ⟨B0y, fun hb => ?_⟩
    rcases slowBlock_matched hb hy2 0 (by norm_num) with h | h
    · exact y2 (by simpa using h)
    · exact y2f (by simpa using h)
  have hQ := Q_mountain_split x y hx2 r a T false ha hs hy
  have hQ' := Q_mountain_split x y' hx2 r a T true ha hs hy'
  have hQyy' : ∀ s, Q s (MMN.word y') = Q s (MMN.word y) := fun s => by
    have := hQ s; have := hQ' s; omega
  have hgyy' : ∀ s, gap (MMN.word y') s = gap (MMN.word y) s := fun s => by
    simp only [gap, hQyy']
  have hv1 : v1 y = 1 := v1_eq_one y hy2 (cnt1_one_block y hy2 q B0y)
  have hv1' : v1 y' = 1 := by
    have : v1 y' = v1 y := by simp only [v1, nu, hQyy']; rfl
    omega
  have q0 := hQ 0
  rw [if_pos (Nat.zero_le _), if_pos le_rfl] at q0
  have hnuy : 2 ≤ nuV y := by
    have : nuV x = Q 0 (MMN.word x) - Q 1 (MMN.word x) := rfl
    show 2 ≤ Q 0 (MMN.word y) - Q 1 (MMN.word y)
    have q1 := hQ 1
    rw [if_neg (by omega : ¬ 1 ≤ 0)] at q1
    split_ifs at q1 <;> omega
  refine ⟨hcy ▸ Finset.card_pos.mpr ⟨q, y0⟩, hv1, hv1',
    psi_eq_of_Q_eq _ _ (by simp [MMN.word]) hQyy', hnuy, q, hR, ⟨y0, y1, y2, y2f, hy'eq⟩, ?_⟩
  intro ha2
  have hne : x.Nonempty := by
    rw [← Finset.card_pos, ← hcy]; exact Finset.card_pos.mpr ⟨q, y0⟩
  have hlow := gap_low x hx2 hne
  rw [← hav] at hlow
  have gx0 : nuV x = Q 0 (MMN.word x) - Q 1 (MMN.word x) := rfl
  have gxa := hlow (a - 1) (by omega)
  have gx1 := hlow 1 (by omega)
  have qa := hQ a
  rw [if_neg (by omega : ¬ a ≤ a - 1), if_neg (by omega : ¬ a ≤ 0)] at qa
  have qa1 := hQ (a - 1)
  rw [if_pos le_rfl, if_neg (by omega : ¬ a - 1 ≤ 0)] at qa1
  have q1 := hQ 1
  rw [if_pos (by omega : 1 ≤ a - 1), if_neg (by omega : ¬ 1 ≤ 0)] at q1
  unfold gap at gxa gx1
  simp only [zero_add] at gxa gx1
  rw [show a - 1 + 1 = a by omega] at gxa
  have gy0 : gap (MMN.word y) 0 = nuV x + 1 := by
    simp only [gap, zero_add]; omega
  have gya : gap (MMN.word y) (a - 1) + 2 = gap (MMN.word y) 0 := by
    rw [gy0]; simp only [gap]; rw [show a - 1 + 1 = a by omega]
    omega
  have V : V23 y := V23_of_gap y (by omega) (a - 1) (by omega) gya
  have V' : V23 y' := V23_of_gap y' (by rw [hgyy']; omega) (a - 1) (by omega)
    (by rw [hgyy', hgyy']; exact gya)
  refine ⟨V, V', ?_⟩
  rcases Nat.lt_or_ge 2 a with ha3 | ha2'
  · left
    have q2 := hQ 2
    rw [if_pos (by omega : 2 ≤ a - 1), if_neg (by omega : ¬ 2 ≤ 0)] at q2
    simp only [Nat.reduceAdd] at gx1
    rw [cnt1_eq_gap]; simp only [gap, zero_add, Nat.reduceAdd]
    omega
  · right
    have ha2e : a = 2 := by omega
    have q2 := hQ 2
    rw [if_neg (by omega : ¬ 2 ≤ a - 1), if_neg (by omega : ¬ 2 ≤ 0)] at q2
    simp only [Nat.reduceAdd] at gx1
    have hc2 : cnt1 y = 2 := by
      rw [cnt1_eq_gap]; simp only [gap, zero_add, Nat.reduceAdd]; omega
    have hyP : (sym y).rotate r =
        [.free] ++ ([.one, .zero, .free] ++ ([.one, .zero, .free] ++ T)) := by
      rw [hyA, hA, ha2e]; simp [bb, dk]
    obtain ⟨-, hRp, hSp, hTp, -, cs2, hQp⟩ :=
      pair_data y hy2 hn5 r [.free] T good_free hgT hyP _ rfl
    have hp3 : q - 3 = ((r + [Sym.free].length : ℕ) : Fin n) := by
      rw [hq, hAl, ha2e]; simp only [List.length_singleton]; push_cast; ring
    have hp2 : q - 2 = ((r + [Sym.free].length : ℕ) : Fin n) + 1 := by
      rw [hq, hAl, ha2e]; simp only [List.length_singleton]; push_cast; ring
    rw [hp3, hp2]
    have hs2 : 2 * (sw ((r + [Sym.free].length : ℕ) : Fin n) y).card < n := by
      rw [card_sw]; exact hy2
    refine ⟨hc2, hRp, hSp, hTp, ?_, by rw [card_sw, hcy], v1_eq_one _ hs2 (by omega), ?_⟩
    · have : cnt1 (sw ((r + [Sym.free].length : ℕ) : Fin n) y) = cnt1 y := by
        simp only [cnt1, hQp]
      omega
    · intro he
      have h1 := sym_sw_at y hy2 hn5 r [.free] _ hyP
      rw [he, hyA', hA, ha2e] at h1
      simp [bb, dk] at h1

end MMN.O23
