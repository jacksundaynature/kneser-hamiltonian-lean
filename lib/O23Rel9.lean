import O23Pair

/-! # O2/O3, part R9: what rule `α₉` produces

Counts from the symbol strings (`Q_of_symbols`): `x` and `y = α₉(x)` both have
`Q_s = bq_s(u) + 2·(1 - s)`; the pushed `sw q y` has the same counts (`pair_data`). The condition
`1 < v₃` of `α₉` bounds the speed-1 count by `2`. -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem rel9_data (hN : N8In) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (h : Rel 9 false 0 x y) :
    y.card = x.card ∧ 0 < x.card ∧ v1 y = 1 ∧ psiX y = psiX x ∧ 2 ≤ nuV y ∧ cnt1 y = 2 ∧
      ∃ q, Rm y q ∧ S1 y (sw q y) q ∧ Train (sw q y) (q + 1) ∧ cnt1 (sw q y) = 2 ∧
        (sw q y).card = x.card ∧ v1 (sw q y) = 1 := by
  have hcy := rule_card 9 false 0 x y hn h
  have hψ := part9 0 x y hn h
  obtain ⟨r, u, c, e, ⟨-, hu, hs, -, hnu3, hv3⟩, hy⟩ := h
  have hx2 : 2 * x.card < n := by omega
  have hy2 : 2 * y.card < n := by omega
  have hgu : Good (dk u) := good_dk u hu.1
  have hFe : F e ++ [Sym.free] = .free :: F e := by
    simp only [F, ← List.replicate_succ', List.replicate_succ]
  set A : List Sym := dk u ++ [.free, .free] ++ F c with hA
  have hyA : (sym y).rotate r = A ++ ([.one, .zero, .free] ++ ([.one, .zero, .free] ++ F e)) := by
    rw [hy, hA]; simp [img9, hFe]
  have hlen : A.length + 6 + e = n := by
    have := congrArg List.length hyA; simp [F] at this; omega
  have hAl : 2 ≤ A.length := by rw [hA]; simp [F]; omega
  have hn5 : 5 ≤ n := by omega
  have hgA : Good A := good_append _ _ (good_append _ _ hgu (by simp)) (good_F c)
  obtain ⟨y0, hR, hS, hT, cy2, cs2, hQs⟩ :=
    pair_data y hy2 hn5 r A (F e) hgA (good_F e) hyA _ rfl
  set q : Fin n := ((r + A.length : ℕ) : Fin n)
  have hs2 : 2 * (sw q y).card < n := by rw [card_sw]; exact hy2
  have hQx : ∀ s, Q s (MMN.word x) = MMN.bq s u + ((1 - s) + (1 - s)) := by
    intro s
    rw [Q_of_symbols x r _ hs (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _
      (good_append _ _ (good_append _ _ hgu good_ten) (good_F c)) (good_F 3)) good_ten) (good_F e))
      good_free) (by simp) s]
    simp [List.append_assoc, SQ_append _ _ _ hgu]
  have hQy : ∀ s, Q s (MMN.word y) = Q s (MMN.word x) := by
    intro s
    rw [Q_of_symbols y r _ hyA (good_append _ _ hgA (good_append _ _ good_tenf
      (good_append _ _ good_tenf (good_F e)))) (by simp) s, hQx, hA]
    simp [List.append_assoc, SQ_append _ _ _ hgu]
  have hc2 := cnt1_le_two x hx2 hnu3 hv3
  have cy : cnt1 y = cnt1 x := by simp only [cnt1, hQy]
  have cs : cnt1 (sw q y) = cnt1 x := by simp only [cnt1, hQs, hQy]
  refine ⟨hcy, hcy ▸ Finset.card_pos.mpr ⟨q, y0⟩, v1_eq_one y hy2 (by omega), hψ, ?_, by omega,
    q, hR, hS, hT, by omega, by rw [card_sw, hcy], v1_eq_one (sw q y) hs2 (by omega)⟩
  have : nuV y = nuV x := by simp only [nuV, gap, hQy]
  omega

end MMN.O23
