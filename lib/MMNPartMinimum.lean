import MMNPartVertex
import MMNPartVertexDefs

namespace MMN.Part

variable {n : ℕ} [NeZero n]

/-- If there is at least one speed, the smallest speed counts the levels at which all speeds
exceed the level. -/
theorem vv_one_of_pos (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < nuV x) :
    vv x 1 = ((List.range n).filter fun s => decide (gap (MMN.word x) s = nuV x)).length := by
  change 0 < gap (MMN.word x) 0 at hpos
  have hidx : gap (MMN.word x) 0 - 1 < gap (MMN.word x) 0 := by omega
  have hlen : (MMN.word x).length = n := by simp [MMN.word]
  simp only [vv, Vl, nuV, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
    Option.map_some, Option.getD_some, hlen]
  apply congrArg List.length
  apply List.filter_congr
  intro s _
  have hle := (antitone_nat_of_succ_le (gap_antitone x hx)) (Nat.zero_le s)
  have heq : (gap (MMN.word x) 0 - 1 < gap (MMN.word x) s) ↔
      gap (MMN.word x) s = gap (MMN.word x) 0 := by omega
  exact decide_eq_decide.mpr heq

/-- The smallest-speed formula holds for any nonempty vertex. -/
theorem vv_one_of_nonempty (x : Finset (Fin n)) (hx : 2 * x.card < n) (hne : x.Nonempty) :
    vv x 1 = ((List.range n).filter fun s => decide (gap (MMN.word x) s = nuV x)).length := by
  apply vv_one_of_pos x hx
  apply Nat.pos_of_ne_zero
  intro hzero
  change gap (MMN.word x) 0 = 0 at hzero
  obtain ⟨he, hp⟩ := isPart_psiX x hx
  have hsum : (psiX x).sum = x.card := hp.2.2
  rw [he] at hsum
  have hc : x.card = 0 := by simpa [Vl, hzero] using hsum.symm
  exact (Finset.card_pos.mpr hne).ne' hc

#print axioms vv_one_of_pos
#print axioms vv_one_of_nonempty

end MMN.Part
