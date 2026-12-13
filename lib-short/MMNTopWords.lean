import MMNGliderAll
import MMNGlue
namespace MMN.Top
open KneserW KneserFactor MMN.Glider Fin.CommRing
theorem r10_single_run (k m : ℕ) :
    r10 (List.replicate (k + 1) true ++ List.replicate (m + 1) false) =
      List.replicate k true ++ List.replicate m false := by
  have : ∀ m, r10 (List.replicate m false) = List.replicate m false := fun m => by induction m <;> simp_all [List.replicate_succ]
  induction k <;> simp_all [List.replicate_succ, r10_tt]
theorem word_sBlock_rotate {n k : ℕ} [NeZero n] (hk : k ≤ n) (i : Fin n) :
    (word (MMN.sBlock n k i.val)).rotate i.val =
      List.replicate k true ++ List.replicate (n - k) false := by
  rw [MMN.word_rotate]
  refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
  have hjn : j < n := by simpa using hj
  have hm : i + ((j : ℕ) : Fin n) ∈ MMN.sBlock n k i.val ↔ j < k := by
    simpa using (MMN.mem_sBlock (i := i.val) hk hjn)
  grind
theorem first_gap_sBlock {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkn : k < n)
    (i : Fin n) :
    Q 0 (word (MMN.sBlock n k i.val)) - Q 1 (word (MMN.sBlock n k i.val)) = 1 := by
  rw [Q_isRotated 0 ⟨i.val, word_sBlock_rotate hkn.le i⟩, Q_isRotated 1 ⟨i.val, word_sBlock_rotate hkn.le i⟩]
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, n - (k + 1) = m + 1 := ⟨n - k - 2, by omega⟩
  simp [hm, Q, rc_of_head _ (by simp [List.replicate_succ] : (List.replicate (k + 1) true ++ List.replicate (m + 1) false).head? ≠ some false), r10_single_run, List.count_replicate]
end MMN.Top
