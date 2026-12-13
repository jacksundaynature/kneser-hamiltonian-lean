import MMNGliderHeight

namespace MMN.Glider
open KneserW

/-- Actual crossing and maximality properties of the selected up-step. -/
theorem lastUp_spec (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k ≤ maxH l) :
    lastUp l k < peak l ∧ l.getD (lastUp l k) false = true ∧
    hAt l (lastUp l k + 1) = (k : ℤ) ∧
    ∀ t, t < peak l → l.getD t false = true → hAt l (t+1) = (k : ℤ) →
      t ≤ lastUp l k := by
  have hp := peak_spec l
  obtain ⟨t, _, ht, hb, he⟩ := up_cross l 0 (peak l) k (Nat.zero_le _) hp.1
    (by simp; omega) (by rw [hp.2]; exact_mod_cast hH)
  have hs := last_filter_range (peak l)
    (fun t => l.getD t false && decide (hAt l (t+1) = (k : ℤ)))
    ⟨t, ht, by simp only [hb, he, decide_true, Bool.and_self]⟩
  change lastUp l k < peak l ∧ _ at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  exact ⟨hs.1, hs.2.1.1, hs.2.1.2, fun t ht hb he => hs.2.2 t ht ⟨hb, he⟩⟩

/-- Actual crossing and maximality properties of the selected down-step. -/
theorem lastDown_spec (l : List Bool) (hl : ht l = 0) {k : ℕ}
    (hk : 1 ≤ k) (hH : k ≤ maxH l) :
    peak l ≤ lastDown l k ∧ lastDown l k < l.length ∧
    l.getD (lastDown l k) true = false ∧ hAt l (lastDown l k) = (k : ℤ) ∧
    ∀ t, t < l.length → peak l ≤ t → l.getD t true = false →
      hAt l t = (k : ℤ) → t ≤ lastDown l k := by
  have hp := peak_spec l
  obtain ⟨t, hp', ht, hb, he⟩ := down_cross l (peak l) l.length k hp.1 le_rfl
    (by rw [hp.2]; exact_mod_cast hH) (by simp [hl]; omega)
  have hs := last_filter_range l.length
    (fun t => decide (peak l ≤ t) && !(l.getD t true) && decide (hAt l t = (k : ℤ)))
    ⟨t, ht, by simp only [hp', hb, he, decide_true, Bool.not_false, Bool.and_self]⟩
  change lastDown l k < l.length ∧ _ at hs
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

theorem lastUp_order (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    lastUp l k < lastUp l (k+1) := by
  have hs := lastUp_spec l hk (by omega : k ≤ maxH l)
  have hs' := lastUp_spec l (by omega : 1 ≤ k+1) hH
  have ht := hAt_step l (lastUp l k) (by have := (peak_spec l).1; omega) false
  rw [hs.2.1] at ht
  simp only [ite_true] at ht
  by_contra h
  rcases eq_or_lt_of_le (by omega : lastUp l (k+1) ≤ lastUp l k) with he | he
  · rw [he] at hs'
    have := hs'.2.2.1
    have := hs.2.2.1
    omega
  · have := lastUp_floor l (by omega : 1 ≤ k+1) hH
      (by omega : lastUp l (k+1)+1 ≤ lastUp l k) (by omega)
    have := hs.2.2.1
    omega

theorem lastDown_order (l : List Bool) (hl : ht l = 0) {k : ℕ}
    (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) : lastDown l (k+1) < lastDown l k := by
  have hs := lastDown_spec l hl hk (by omega : k ≤ maxH l)
  have hs' := lastDown_spec l hl (by omega : 1 ≤ k+1) hH
  by_contra h
  rcases eq_or_lt_of_le (by omega : lastDown l k ≤ lastDown l (k+1)) with he | he
  · rw [he] at hs
    have := hs.2.2.2.1
    have := hs'.2.2.2.1
    omega
  · have := lastDown_ceiling l hl hk (by omega : k ≤ maxH l)
      (by omega : lastDown l k+1 ≤ lastDown l (k+1)) hs'.2.1.le
    have := hs'.2.2.2.1
    omega

theorem bulge_dyck (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    IsDyck (seg l (lastUp l k + 1) (lastUp l (k+1))) := by
  have hs := lastUp_spec l hk (by omega : k ≤ maxH l)
  have hs' := lastUp_spec l (by omega : 1 ≤ k+1) hH
  have ho := lastUp_order l hk hH
  have ht := hAt_step l (lastUp l (k+1)) (by have := (peak_spec l).1; omega) false
  rw [hs'.2.1] at ht
  simp only [ite_true] at ht
  apply dyck_seg l (by omega)
  · have := hs.2.2.1; have := hs'.2.2.1; push_cast at *; omega
  · intro t hat htb
    rw [hs.2.2.1]
    exact lastUp_floor l hk (by omega) hat (by omega)

theorem dent_dyck (l : List Bool) (hl : ht l = 0) {k : ℕ}
    (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    IsDyck ((seg l (lastDown l (k+1) + 1) (lastDown l k)).map not) := by
  have hs := lastDown_spec l hl hk (by omega : k ≤ maxH l)
  have hs' := lastDown_spec l hl (by omega : 1 ≤ k+1) hH
  have ho := lastDown_order l hl hk hH
  have ht := hAt_step l (lastDown l (k+1)) hs'.2.1 true
  rw [hs'.2.2.1] at ht
  simp only [Bool.false_eq_true, ite_false] at ht
  apply dyck_not_seg l (by omega)
  · have := hs.2.2.2.1; have := hs'.2.2.2.1; push_cast at *; omega
  · intro t hat htb
    have := lastDown_ceiling l hl (by omega : 1 ≤ k+1) hH hat (by omega)
    have := hs'.2.2.2.1
    push_cast at *; omega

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
