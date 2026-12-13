import MMNRulesSpeeds
import MMNRulesRealize
import MMNRulesMountain

/-! A nonempty Dyck block with one first-round deletion is a single mountain. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing

theorem zero_loss_count : ∀ L : List Bool, L.getLast? ≠ some true →
    (r10 L).count true = L.count true → L.count true = 0
  | [], _, _ => by simp
  | [true], hl, _ => by simp at hl
  | false :: L, hl, he => by
    have ht : L.getLast? ≠ some true := by cases L <;> simpa using hl
    have hc : (r10 L).count true = L.count true := by simpa using he
    simpa using zero_loss_count L ht hc
  | true :: false :: L, _, he => by
    have hh := count_r10_le L
    simp only [r10_tf, List.count_cons] at he
    simp at he
    omega
  | true :: true :: L, hl, he => by
    have ht : (true :: L).getLast? ≠ some true := by simpa using hl
    have hc : (r10 (true :: L)).count true = (true :: L).count true := by
      simpa only [r10_tt, List.count_cons, beq_self_eq_true, ↓reduceIte, Nat.add_right_cancel_iff] using he
    have hh := zero_loss_count (true :: L) ht hc
    simp at hh

theorem eq_falses_of_count_zero (L : List Bool) (h : L.count true = 0) :
    L = List.replicate L.length false := by
  induction L with
  | nil => simp
  | cons b L ih =>
    cases b with
    | false =>
      have hz : L.count true = 0 := by simpa using h
      rw [List.length_cons, List.replicate_succ, ← ih hz]
    | true => simp at h

theorem initial_true_run : ∀ L : List Bool,
    ∃ a, L = List.replicate a true ∨ ∃ t, L = List.replicate a true ++ false :: t
  | [] => ⟨0, Or.inl (by simp)⟩
  | false :: L => ⟨0, Or.inr ⟨L, by simp⟩⟩
  | true :: L => by
    obtain ⟨a, ha | ⟨t, ht⟩⟩ := initial_true_run L
    · exact ⟨a + 1, Or.inl (by simp [List.replicate_succ, ha])⟩
    · exact ⟨a + 1, Or.inr ⟨t, by simp [List.replicate_succ, ht]⟩⟩

theorem r10_true_run (a : ℕ) (t : List Bool) :
    r10 (List.replicate (a + 1) true ++ false :: t) = List.replicate a true ++ r10 t := by
  induction a with
  | zero => simp
  | succ a ih =>
    simpa only [List.replicate_succ, List.cons_append, r10_tt] using congrArg (true :: ·) ih

theorem one_peak_mountain (w : List Bool) (hw : Dp w)
    (hp : MMN.bq 0 w - MMN.bq 1 w = 1) : w = bb (hgt w) := by
  obtain ⟨a, ha | ⟨t, he⟩⟩ := initial_true_run w
  · have hh := hw.1.1
    rw [ha, ht_count] at hh
    simp [List.count_replicate] at hh
    have hz : a = 0 := by omega
    have : w = [] := by simpa [hz] using ha
    exact False.elim (hw.2 this)
  · have hapos : 0 < a := by
      by_contra hh
      have hz : a = 0 := by omega
      have ht := hw.1.2 1
      rw [he, hz] at ht
      simp at ht
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have hlw : w.getLast? ≠ some true := by
      obtain ⟨m, hm⟩ := hw.1.shape hw.2
      rw [hm]
      change ((true :: m) ++ [false]).getLast? ≠ some true
      rw [List.getLast?_append]
      simp
    have hlt : t.getLast? ≠ some true := by
      intro hh
      apply hlw
      rw [he, List.getLast?_append]
      cases t with
      | nil => simp at hh
      | cons b t => simpa using hh
    have hsame : (r10 t).count true = t.count true := by
      have hmono := count_r10_le t
      change w.count true - (r10 w).count true = 1 at hp
      rw [he, hk, r10_true_run] at hp
      simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
        List.count_cons, show (false == true) = false from rfl, Bool.false_eq_true, Nat.add_zero] at hp
      omega
    have ht := eq_falses_of_count_zero t (zero_loss_count t hlt hsame)
    have hlen : t.length + 1 = a := by
      have hh := hw.1.1
      rw [he, ht_count] at hh
      simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
        List.count_cons, show (false == true) = false from rfl, Bool.false_eq_true, Nat.add_zero, List.length_append,
        List.length_replicate, List.length_cons] at hh
      rw [zero_loss_count t hlt hsame] at hh
      omega
    have hmount : w = bb a := by
      rw [he, ht, bb]
      congr 1
      rw [← List.replicate_succ, hlen]
    rw [hmount, height_bb]

end MMN.Rules
