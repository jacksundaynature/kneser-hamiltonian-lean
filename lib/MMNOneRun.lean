import MMNTopWords
import MMNPart

/-!
# Recognizing a single run from the first deletion gap

A word ending in zero with no deleted pair contains only zeros. If precisely one
pair is deleted, its ones form one nonempty interval. This elementary argument
avoids any assumptions about the higher deletion rounds.
-/

namespace MMN.Top
open KneserW KneserFactor MMN.Glider MMN.Part Fin.CommRing

theorem last_ne_true_tail {a : Bool} {l : List Bool}
    (h : (a :: l).getLast? ≠ some true) : l.getLast? ≠ some true := by
  intro he
  apply h
  simp [List.getLast?_cons, he]

/-- No deleted pair and no final one implies that every symbol is zero. -/
theorem zero_gap_all_false : ∀ l : List Bool, l.getLast? ≠ some true →
    l.count true = (r10 l).count true → l = List.replicate l.length false
  | [], _, _ => by simp
  | [true], h, _ => by simp at h
  | false :: t, h, he => by
      have ht := zero_gap_all_false t (last_ne_true_tail h) (by simpa using he)
      simpa [List.replicate_succ] using congrArg (List.cons false) ht
  | true :: false :: t, _, he => by
      have hl := count_r10_le t
      simp only [List.count_cons, r10_tf] at he
      simp at he
      omega
  | true :: true :: t, h, he => by
      have ht := zero_gap_all_false (true :: t) (last_ne_true_tail h) (by simpa using he)
      have hc := congrArg (List.count true) ht
      simp [List.count_replicate] at hc
termination_by l => l.length

/-- One deleted pair and no final one gives a single nonempty run of ones. -/
theorem one_gap_shape : ∀ l : List Bool, l.getLast? ≠ some true →
    l.count true = (r10 l).count true + 1 →
    ∃ a b c, l = List.replicate a false ++ List.replicate (b + 1) true ++
      List.replicate (c + 1) false
  | [], _, he => by simp at he
  | [true], h, _ => by simp at h
  | false :: t, h, he => by
      obtain ⟨a, b, c, ht⟩ := one_gap_shape t (last_ne_true_tail h) (by simpa using he)
      exact ⟨a + 1, b, c, by simpa [List.replicate_succ] using congrArg (List.cons false) ht⟩
  | true :: false :: t, h, he => by
      have hz : t.count true = (r10 t).count true := by simpa using he
      have ht := zero_gap_all_false t (last_ne_true_tail (last_ne_true_tail h)) hz
      refine ⟨0, 0, t.length, ?_⟩
      simpa [List.replicate_succ] using congrArg (fun u => true :: false :: u) ht
  | true :: true :: t, h, he => by
      obtain ⟨a, b, c, ht⟩ := one_gap_shape (true :: t) (last_ne_true_tail h) (by simpa using he)
      cases a with
      | zero =>
          refine ⟨0, b + 1, c, ?_⟩
          simpa [List.replicate_succ] using congrArg (List.cons true) ht
      | succ a => simp [List.replicate_succ] at ht
termination_by l => l.length

/-- Equality of characteristic words determines the vertex. -/
theorem word_injective {n : ℕ} [NeZero n] :
    Function.Injective (MMN.word : Finset (Fin n) → List Bool) := by
  intro x y he
  have hf := List.ofFn_inj.mp he
  ext j
  have hj := congrFun hf j
  simpa using hj

/-- A first deletion gap of one forces a cyclic interval. -/
theorem sBlock_of_first_gap_one {n : ℕ} [NeZero n]
    (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hgap : Q 0 (MMN.word x) - Q 1 (MMN.word x) = 1) :
    ∃ i < n, x = MMN.sBlock n x.card i := by
  obtain ⟨cut, hcx, hcf⟩ := MMN.exists_unmatched x hx
  obtain ⟨Ds, hne, hD, hw, _⟩ := MMN.cut_exists x hx cut hcx hcf
  have hr : MMN.word x ~r xU Ds := ⟨cut.val, hw⟩
  have hlast : (xU Ds).getLast? ≠ some true := by
    have hh : (xU Ds).getLast? = some false := by
      apply getLast_flatten _ (by simpa using hne)
      intro U hU
      obtain ⟨D, hmem, rfl⟩ := List.mem_map.mp hU
      exact (hD D hmem).getLast
    simp [hh]
  rw [Q_isRotated 0 hr, Q_isRotated 1 hr] at hgap
  have hdel : (xU Ds).count true = (r10 (xU Ds)).count true + 1 := by
    have hg : (xU Ds).count true - (r10 (xU Ds)).count true = 1 := by
      simpa [Q, rc_of_not _ hlast] using hgap
    omega
  obtain ⟨a, b, c, hshape⟩ := one_gap_shape (xU Ds) hlast hdel
  have hc : (xU Ds).count true = x.card := by
    have hq := Q_isRotated 0 hr
    simpa [Q, count_word] using hq.symm
  have hb : b + 1 = x.card := by
    simpa [hshape, List.count_replicate] using hc
  have hlen : a + (b + 1) + (c + 1) = n := by
    have hl := congrArg List.length hw
    simpa [MMN.word, hshape, Nat.add_assoc] using hl.symm
  let i : Fin n := cut + (a : Fin n)
  have hrot : (MMN.word x).rotate i.val =
      List.replicate x.card true ++ List.replicate (n - x.card) false := by
    rw [← word_rotate_offset x cut a, hw, hshape, List.append_assoc]
    have ha : a = (List.replicate a false).length := by simp
    conv_lhs => arg 2; rw [ha]
    rw [List.rotate_append_length_eq]
    rw [List.append_assoc, ← List.replicate_add, hb]
    congr 2
    omega
  refine ⟨i.val, i.isLt, word_injective (List.rotate_injective i.val ?_)⟩
  exact hrot.trans (word_sBlock_rotate (by omega) i).symm

end MMN.Top
