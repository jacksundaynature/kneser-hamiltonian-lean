import O23Gap
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rel24_data (hN : N8In) (i : ℕ) (hi : i = 2 ∨ i = 4) (x y y' : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : Rel i false 0 x y) (h' : Rel i true 0 x y') :
    y.card = x.card ∧ y'.card = x.card ∧ 0 < x.card ∧ v1 y = 1 ∧ v1 y' = 1 ∧ psiX y' = psiX y ∧
      2 ≤ nuV y ∧ ∃ q, Rm y q ∧ S1 y y' q ∧
        (psiX y = psiX x ∨
          (Succ x.card (psiX y) (psiX x) ∧ V23 y ∧ V23 y' ∧
            (cnt1 y = 1 ∨
              (cnt1 y = 2 ∧ Rm y (q - 3) ∧ S1 y (sw (q - 3) y) (q - 3) ∧
                Train (sw (q - 3) y) (q - 2) ∧ cnt1 (sw (q - 3) y) = 2 ∧
                (sw (q - 3) y).card = x.card ∧ v1 (sw (q - 3) y) = 1 ∧ sw (q - 3) y ≠ y')))) := by
  have hcy := rule_card i false 0 x y hn h
  have hcy' := rule_card i true 0 x y' hn h'
  have key : ∀ v (w : Finset (Fin n)), Rel i v 0 x w → ∃ r a T, r < n ∧ 1 ≤ a ∧ a = vv x 1 ∧
      2 ≤ nuV x ∧ (sym x).rotate r = dk (bb a) ++ .free :: .free :: .free :: T ∧
      (∃ j < 2 * a, ((r + j : ℕ) : Fin n) = 0) ∧
      (sym w).rotate r = [.free] ++ dk (bb (a - 1)) ++ [.free] ++ var3 v ++ T := by
    rcases hi with rfl | rfl <;> intro v w h
    · obtain ⟨r, a, t, ⟨hr, ha, hs, ⟨j, -, hj, hpj⟩, hv, hav, -⟩, hy⟩ := h
      exact ⟨r, a, t, hr, ha, hav, hv, by simpa [dk_bb_pos a ha, F, List.append_assoc] using hs,
        ⟨j, hj, hpj⟩, by simpa only [img2, dk_bb, List.append_assoc] using hy⟩
    · obtain ⟨r, a, c, t, ⟨hr, ha, hs, ⟨j, -, hj, hpj⟩, hv, hav, -⟩, hy⟩ := h
      exact ⟨r, a, F c ++ t, hr, ha, hav, hv, by simpa only [dk_bb_pos a ha, F, List.replicate_succ,
        List.replicate_zero, List.append_assoc, List.cons_append, List.nil_append] using hs,
        ⟨j, by omega, hpj⟩, by simpa only [img4, dk_bb, List.append_assoc] using hy⟩
  have hfin : psiX y = psiX x ∨ 2 ≤ vv x 1 ∧ Succ x.card (psiX y) (psiX x) := by
    rcases hi with rfl | rfl
    · obtain ⟨r, a, t, hx, hy⟩ := h
      exact Or.inr ⟨by have := hx.2.2.2.2.2.1; have := hx.2.2.2.2.2.2; have := hx.2.1; omega,
        part2 false 0 x y hn r a t hx hy⟩
    · obtain ⟨r, a, c, t, hx, hy⟩ := h
      have hψ := part4 false 0 x y hn r a c t hx hy
      obtain ⟨-, ha, -, -, -, hav, hodd, -⟩ := hx
      rcases Nat.lt_or_ge a 2 with ha1 | ha3
      exacts [Or.inl (hψ.2 (by omega)), Or.inr ⟨by omega, hψ.1 (by omega)⟩]
  obtain ⟨r, a, T, hr, ha, hav, hnu, hS, ⟨j, hj, hpj⟩, hy⟩ := key false y h
  obtain ⟨r', a', T', hr', -, hav', -, hS', ⟨j', hj', hpj'⟩, hy'⟩ := key true y' h'
  obtain rfl : a = a' := hav.trans hav'.symm
  obtain rfl := mountain_anchor x 0 r r' a _ _ hr hr' hS hS' j j' hj hj' hpj hpj'
  obtain rfl : T = T' := by simpa using List.append_cancel_left (hS.symm.trans hS')
  have hs : (sym x).rotate r = dk (bb a) ++ [.free, .free, .free] ++ T := by simpa using hS
  have hx2 : 2 * x.card < n := by omega
  have hy2 : 2 * y.card < n := by omega
  set A : List Sym := [.free] ++ dk (bb (a - 1)) ++ [.free] with hA
  have hAl : A.length = 2 * a := by rw [hA]; simp [bb, dk]; omega
  have hyA : (sym y).rotate r = A ++ ([.one, .zero, .free] ++ T) := by rw [hy, hA]; simp [var3]
  have hyA' : (sym y').rotate r = A ++ ([.free, .one, .zero] ++ T) := by rw [hy', hA]; simp [var3]
  have hlen := congrArg List.length hyA
  simp at hlen
  have hn5 : 5 ≤ n := by omega
  set q : Fin n := ((r + A.length : ℕ) : Fin n) with hq
  obtain ⟨y0, y1, y2, y2f⟩ : q ∈ y ∧ q + 1 ∉ y ∧ q + 2 ∉ y ∧ q + 2 ∉ fac y :=
    open_of_string y r A T hyA
  have B0y := (slow_open y hy2 q y0 y1 y2 y2f).2
  have hQ := Q_mountain_split x y hx2 r a T false ha hs hy
  have hQyy' : ∀ s, Q s (MMN.word y') = Q s (MMN.word y) := fun s => by
    have := hQ s; have := Q_mountain_split x y' hx2 r a T true ha hs hy' s; omega
  have hv1 : v1 y = 1 := v1_eq_one y hy2 (cnt1_one_block y hy2 q B0y)
  have q0 := hQ 0
  have q1 := hQ 1
  rw [if_pos (Nat.zero_le _), if_pos le_rfl] at q0
  rw [if_neg (by omega : ¬ 1 ≤ 0)] at q1
  have gx0 : nuV x = Q 0 (MMN.word x) - Q 1 (MMN.word x) := rfl
  refine ⟨hcy, hcy', hcy ▸ Finset.card_pos.mpr ⟨q, y0⟩, hv1, by simp only [v1, nu, hQyy']; exact hv1,
    psi_eq_of_Q_eq _ _ (by simp [MMN.word]) hQyy',
    show 2 ≤ Q 0 (MMN.word y) - Q 1 (MMN.word y) by split_ifs at q1 <;> omega, q, ⟨B0y, fun hb => ?_⟩,
    ⟨y0, y1, y2, y2f, sym_injective (List.rotate_injective r
      (hyA'.trans (sym_sw_at y hy2 hn5 r A T hyA).symm))⟩, ?_⟩
  · rcases slowBlock_matched hb hy2 0 (by norm_num) with h | h
    exacts [y2 (by simpa using h), y2f (by simpa using h)]
  rcases hfin with h | ⟨ha2, hψ⟩
  · exact Or.inl h
  rw [← hav] at ha2
  refine Or.inr ⟨hψ, ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have hlow := gap_low x hx2 (Finset.card_pos.mp (hcy ▸ Finset.card_pos.mpr ⟨q, y0⟩))
  rw [← hav] at hlow
  have gxa := hlow b (by omega)
  have gx1 := hlow 1 (by omega)
  have qa := hQ (b + 1)
  have qa1 := hQ b
  have q2 := hQ 2
  simp only [gap, zero_add, Nat.reduceAdd] at gxa gx1
  simp [show 1 ≤ b by omega, show b ≠ 0 by omega] at qa qa1 q1 q2
  have gya : gap (MMN.word y) b + 2 = gap (MMN.word y) 0 := by simp only [gap, zero_add]; omega
  have hgyy' : ∀ s, gap (MMN.word y') s = gap (MMN.word y) s := fun s => by simp only [gap, hQyy']
  refine ⟨V23_of_gap y (by simp only [gap, zero_add]; omega) b (by omega) gya,
    V23_of_gap y' (by rw [hgyy']; simp only [gap, zero_add]; omega) b (by omega)
    (by rw [hgyy', hgyy']; exact gya), ?_⟩
  rcases Nat.lt_or_ge 1 b with ha3 | ha2'
  · left
    simp [show 2 ≤ b by omega] at q2
    rw [cnt1_eq_gap]; simp only [gap, zero_add, Nat.reduceAdd]
    omega
  right
  obtain rfl : b = 1 := by omega
  simp at q2
  have hc2 : cnt1 y = 2 := by
    rw [cnt1_eq_gap]; simp only [gap, zero_add, Nat.reduceAdd]; omega
  have hgT : Good T := by
    have hh := good_tail x hx2 r (dk (bb 2)) (.free :: .free :: T) (good_dk _ (dyck_bb 2))
      (by simpa [List.append_assoc] using hs)
    simpa using hh
  have hyP : (sym y).rotate r =
      [.free] ++ ([.one, .zero, .free] ++ ([.one, .zero, .free] ++ T)) := by
    rw [hyA, hA]; simp [bb, dk]
  obtain ⟨-, hRp, hSp, hTp, -, cs2, hQp⟩ := pair_data y hy2 hn5 r [.free] T good_free
    hgT hyP _ rfl
  have hp3 : q - 3 = ((r + [Sym.free].length : ℕ) : Fin n) := by
    rw [hq, hAl]; simp only [List.length_singleton]; push_cast; ring
  have hp2 : q - 2 = ((r + [Sym.free].length : ℕ) : Fin n) + 1 := by
    rw [hq, hAl]; simp only [List.length_singleton]; push_cast; ring
  rw [hp3, hp2]
  refine ⟨hc2, hRp, hSp, hTp, by simp only [cnt1, hQp]; exact hc2, by rw [card_sw, hcy],
    v1_eq_one _ (by rwa [card_sw]) (by simp only [cnt1, hQp]; omega), fun he => ?_⟩
  have h1 := sym_sw_at y hy2 hn5 r [.free] _ hyP
  rw [he, hyA', hA] at h1
  simp [bb, dk] at h1
end MMN.O23
