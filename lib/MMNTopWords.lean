import MMNGliderAll
import MMNGlue

/-!
# Single-block facts from the word and deletion definitions

These results use only the supplied N7 library and the original definitions of
`Q`, `word`, and `sBlock`. No replacement for `nuV` or `psiX` is introduced.
-/

namespace MMN.Top

open KneserW KneserFactor MMN.Glider Fin.CommRing

/-- In the supplied N7 definition, the total number of gliders is the first Q gap. -/
theorem gliders_length_eq_first_gap {n : ℕ} [NeZero n]
    (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    (gliders x).length = Q 0 (word x) - Q 1 (word x) := by
  have hf : (gliders x).filter (fun g => decide (0 < g.speed)) = gliders x := by
    apply List.filter_eq_self.mpr
    intro g hg
    exact decide_eq_true ((gliders_wf x hx g hg).2)
  simpa only [hf] using gliders_VW x hx 0

theorem r10_replicate_false (m : ℕ) : r10 (List.replicate m false) = List.replicate m false := by
  induction m with
  | zero => simp
  | succ m ih => simpa [List.replicate_succ] using congrArg (List.cons false) ih

/-- A deletion round removes exactly the two symbols at the peak of a single run. -/
theorem r10_single_run (k m : ℕ) :
    r10 (List.replicate (k + 1) true ++ List.replicate (m + 1) false) =
      List.replicate k true ++ List.replicate m false := by
  induction k with
  | zero => simp [List.replicate_succ, r10_replicate_false]
  | succ k ih =>
      simpa only [List.replicate_succ, List.cons_append, r10_tt] using
        congrArg (List.cons true) ih

theorem first_gap_single_run (k m : ℕ) :
    Q 0 (List.replicate (k + 1) true ++ List.replicate (m + 1) false) -
      Q 1 (List.replicate (k + 1) true ++ List.replicate (m + 1) false) = 1 := by
  have hhead : (List.replicate (k + 1) true ++ List.replicate (m + 1) false).head? ≠
      some false := by simp [List.replicate_succ]
  simp [Q, rc_of_head _ hhead, r10_single_run, List.count_replicate]

/-- Reading a cyclic interval from its initial position gives one run of ones. -/
theorem word_sBlock_rotate {n k : ℕ} [NeZero n] (hk : k ≤ n) (i : Fin n) :
    (word (MMN.sBlock n k i.val)).rotate i.val =
      List.replicate k true ++ List.replicate (n - k) false := by
  rw [MMN.word_rotate]
  apply List.ext_getElem (by simp; omega)
  intro j hj hj'
  have hjn : j < n := by simpa using hj
  have hm : i + ((j : ℕ) : Fin n) ∈ MMN.sBlock n k i.val ↔ j < k := by
    simpa only [Nat.cast_add, Fin.cast_val_eq_self] using
      (MMN.mem_sBlock (i := i.val) hk hjn)
  have hjcast : ((j : ℕ) : Fin n) = ⟨j, hjn⟩ := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt hjn]
  rw [hjcast] at hm
  by_cases hjk : j < k
  · simpa [hjk] using hm.mpr hjk
  · simpa [List.getElem_append, hjk] using (mt hm.mp hjk)

/-- The first deletion gap of every nonempty proper cyclic interval is one. -/
theorem first_gap_sBlock {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkn : k < n)
    (i : Fin n) :
    Q 0 (word (MMN.sBlock n k i.val)) - Q 1 (word (MMN.sBlock n k i.val)) = 1 := by
  have hr : (word (MMN.sBlock n k i.val)) ~r
      (List.replicate k true ++ List.replicate (n - k) false) :=
    ⟨i.val, word_sBlock_rotate hkn.le i⟩
  rw [Q_isRotated 0 hr, Q_isRotated 1 hr]
  have h1 : k - 1 + 1 = k := by omega
  have h2 : n - k - 1 + 1 = n - k := by omega
  simpa only [h1, h2] using first_gap_single_run (k - 1) (n - k - 1)

/-- The supplied N7 glider list has exactly one glider on every top vertex. -/
theorem gliders_length_sBlock {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hn : 2 * k < n)
    (i : Fin n) : (gliders (MMN.sBlock n k i.val)).length = 1 := by
  rw [gliders_length_eq_first_gap _ (by rw [MMN.card_sBlock _ (by omega)]; exact hn)]
  exact first_gap_sBlock hk (by omega) i

end MMN.Top
