import MMNGliderHeight
namespace MMN.Glider
open KneserW
theorem lastUp_spec (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k ≤ maxH l) :
    lastUp l k < peak l ∧ l.getD (lastUp l k) false = true ∧
    hAt l (lastUp l k + 1) = (k : ℤ) ∧
    ∀ t, t < peak l → l.getD t false = true → hAt l (t+1) = (k : ℤ) →
      t ≤ lastUp l k := by
  have hp := peak_spec l
  obtain ⟨t, _, ht, hb, he⟩ := up_cross l 0 (peak l) k (Nat.zero_le _) hp.1
    (by simp; omega) (by omega)
  have hs := last_filter_range (peak l)
    (fun t => l.getD t false && decide (hAt l (t+1) = (k : ℤ))) ⟨t, ht, by simp only [hb, he, decide_true, Bool.and_self]⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  exact ⟨hs.1, hs.2.1.1, hs.2.1.2, fun t ht hb he => hs.2.2 t ht ⟨hb, he⟩⟩
theorem lastDown_spec (l : List Bool) (hl : ht l = 0) {k : ℕ}
    (hk : 1 ≤ k) (hH : k ≤ maxH l) :
    peak l ≤ lastDown l k ∧ lastDown l k < l.length ∧
    l.getD (lastDown l k) true = false ∧ hAt l (lastDown l k) = (k : ℤ) ∧
    ∀ t, t < l.length → peak l ≤ t → l.getD t true = false →
      hAt l t = (k : ℤ) → t ≤ lastDown l k := by
  have hp := peak_spec l
  obtain ⟨t, hp', ht, hb, he⟩ := down_cross l (peak l) l.length k hp.1 le_rfl
    (by omega) (by simp [hl]; omega)
  have hs := last_filter_range l.length
    (fun t => decide (peak l ≤ t) && !(l.getD t true) && decide (hAt l t = (k : ℤ)))
    ⟨t, ht, by simp only [hp', hb, he, decide_true, Bool.not_false, Bool.and_self]⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
  exact ⟨hs.2.1.1.1, hs.1, hs.2.1.1.2, hs.2.1.2,
    fun t ht hp hb he => hs.2.2 t ht ⟨⟨hp, hb⟩, he⟩⟩
theorem lastUp_floor (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k ≤ maxH l)
    {t : ℕ} (hat : lastUp l k + 1 ≤ t) (htp : t ≤ peak l) :
    (k : ℤ) ≤ hAt l t := by
  have hs := lastUp_spec l hk hH
  have hp := peak_spec l
  by_contra h
  obtain ⟨u, htu, hup, hb, he⟩ := up_cross l t (peak l) k htp hp.1
    (by omega) (by rw [hp.2]; exact_mod_cast hH)
  have := hs.2.2.2 u hup hb he
  omega
theorem lastDown_ceiling (l : List Bool) (hl : ht l = 0) {k : ℕ}
    (hk : 1 ≤ k) (hH : k ≤ maxH l) {t : ℕ}
    (hbt : lastDown l k + 1 ≤ t) (htl : t ≤ l.length) :
    hAt l t < (k : ℤ) := by
  have hs := lastDown_spec l hl hk hH
  by_contra h
  obtain ⟨u, htu, hul, hb, he⟩ := down_cross l t l.length k htl le_rfl
    (by omega) (by simp [hl]; omega)
  have := hs.2.2.2.2 u hul (by omega) hb he
  omega
theorem lastUp_strict (l : List Bool) {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (hH : m ≤ maxH l) : lastUp l k < lastUp l m := by
  have hs := lastUp_spec l hk (by omega)
  by_contra h
  have := lastUp_floor l (by omega : 1 ≤ m) hH (t := lastUp l k + 1) (by omega) (by omega)
  omega
theorem lastDown_strict (l : List Bool) (hl : ht l = 0) {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k < m) (hH : m ≤ maxH l) : lastDown l m < lastDown l k := by
  have hs := lastDown_spec l hl hk (by omega)
  have hs' := lastDown_spec l hl (by omega : 1 ≤ m) hH
  by_contra h
  rcases (by omega : lastDown l m = lastDown l k ∨ lastDown l k + 1 ≤ lastDown l m) with e | e
  · rw [e] at hs'; omega
  · have := lastDown_ceiling l hl hk (by omega) e hs'.2.1.le; omega
theorem lastUp_order (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    lastUp l k < lastUp l (k+1) := lastUp_strict l hk (by omega) hH
theorem lastDown_order (l : List Bool) (hl : ht l = 0) {k : ℕ}
    (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) : lastDown l (k+1) < lastDown l k :=
  lastDown_strict l hl hk (by omega) hH
theorem bulge_dyck (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    IsDyck (seg l (lastUp l k + 1) (lastUp l (k+1))) := by
  have hs := lastUp_spec l hk (by omega)
  obtain ⟨h3, h4, h5, -⟩ := lastUp_spec l (by omega : 1 ≤ k+1) hH
  have := lastUp_order l hk hH
  have h6 := hAt_step l _ (h3.trans_le (peak_spec l).1) false
  rw [h4] at h6; simp at h6
  exact dyck_seg l (by omega) (by omega) fun t a b => by
    rw [hs.2.2.1]; exact lastUp_floor l hk (by omega) a (by omega)
theorem dent_dyck (l : List Bool) (hl : ht l = 0) {k : ℕ}
    (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    IsDyck ((seg l (lastDown l (k+1) + 1) (lastDown l k)).map not) := by
  have hs := lastDown_spec l hl hk (by omega)
  obtain ⟨-, h3, h4, h5, -⟩ := lastDown_spec l hl (by omega : 1 ≤ k+1) hH
  have := lastDown_order l hl hk hH
  have h6 := hAt_step l _ h3 true
  rw [h4] at h6; simp at h6
  exact dyck_not_seg l (by omega) (by omega) fun t a b => by
    have := lastDown_ceiling l hl (by omega : 1 ≤ k+1) hH a (by omega); omega
theorem top_dyck (l : List Bool) (hl : ht l = 0) (hH : 1 ≤ maxH l) :
    IsDyck ((seg l (peak l) (lastDown l (maxH l))).map not) := by
  have hs := lastDown_spec l hl hH le_rfl
  have hp := peak_spec l
  apply dyck_not_seg l hs.1
  · rw [hs.2.2.2.1, hp.2]
  · intro t _ ht
    rw [hp.2]
    exact hAt_le_maxH l (by omega)
end MMN.Glider
