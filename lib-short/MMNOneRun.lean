import MMNTopWords
import MMNPart
namespace MMN.Top
open KneserW KneserFactor MMN.Glider MMN.Part Fin.CommRing
theorem zero_gap_all_false : ∀ l : List Bool, l.getLast? ≠ some true →
    l.count true = (r10 l).count true → l = List.replicate l.length false
  | [], _, _ => by simp
  | [true], h, _ => by simp at h
  | false :: t, h, he => by
      simpa [List.replicate_succ] using zero_gap_all_false t (by grind) (by simp_all)
  | true :: false :: t, _, he => by
      have := count_r10_le t; simp [List.count_cons, r10_tf] at he; omega
  | true :: true :: t, h, he => by
      simpa [List.count_replicate] using congrArg (List.count true)
        (zero_gap_all_false (true :: t) (by grind) (by simp_all))
theorem one_gap_shape : ∀ l : List Bool, l.getLast? ≠ some true →
    l.count true = (r10 l).count true + 1 →
    ∃ a b c, l = List.replicate a false ++ List.replicate (b + 1) true ++
      List.replicate (c + 1) false
  | [], _, he => by simp at he
  | [true], h, _ => by simp at h
  | false :: t, h, he => by
      obtain ⟨a, b, c, ht⟩ := one_gap_shape t (by grind) (by simp_all)
      exact ⟨a + 1, b, c, by simp [ht, List.replicate_succ]⟩
  | true :: false :: t, h, he => ⟨0, 0, t.length, by
      simpa [List.replicate_succ] using congrArg (fun u => true :: false :: u)
        (zero_gap_all_false t (by grind) (by simp_all))⟩
  | true :: true :: t, h, he => by
      obtain ⟨_ | a, b, c, ht⟩ := one_gap_shape (true :: t) (by grind) (by simp_all)
      · exact ⟨0, b + 1, c, by rw [ht]; simp [List.replicate_succ]⟩
      · simp [List.replicate_succ] at ht
theorem word_injective {n : ℕ} [NeZero n] :
    Function.Injective (MMN.word : Finset (Fin n) → List Bool) :=
  fun x y he => by ext j; simpa using congrFun (List.ofFn_inj.mp he) j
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
  obtain ⟨a, b, c, hshape⟩ := one_gap_shape (xU Ds) hlast (by simp [Q, rc_of_not _ hlast] at hgap; omega)
  have hb : b + 1 = x.card := by simpa [hshape, List.count_replicate, Q, count_word] using (Q_isRotated 0 hr).symm
  have hlen : a + (b + 1) + (c + 1) = n := by simpa [MMN.word, hshape, Nat.add_assoc] using (congrArg List.length hw).symm
  let i : Fin n := cut + (a : Fin n)
  refine ⟨i.val, i.isLt, word_injective (List.rotate_injective i.val (.trans ?_ (word_sBlock_rotate (by omega) i).symm))⟩
  show (MMN.word x).rotate i.val = _
  rw [← word_rotate_offset x cut a, hw, hshape, List.append_assoc]
  have ha : a = (List.replicate a false).length := by simp
  conv_lhs => arg 2; rw [ha]
  rw [List.rotate_append_length_eq, List.append_assoc, ← List.replicate_add, hb]
  congr 2
  omega
end MMN.Top
