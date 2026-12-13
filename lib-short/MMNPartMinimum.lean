import MMNPartVertex
import MMNPartVertexDefs
namespace MMN.Part
variable {n : ℕ} [NeZero n]
theorem vv_one_of_pos (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < nuV x) :
    vv x 1 = ((List.range n).filter fun s => decide (gap (MMN.word x) s = nuV x)).length := by
  change 0 < gap (MMN.word x) 0 at hpos
  simp only [vv, Vl, nuV, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : gap (MMN.word x) 0 - 1 < gap (MMN.word x) 0),
    Option.map_some, Option.getD_some, show (MMN.word x).length = n by simp [MMN.word]]
  exact congrArg List.length (List.filter_congr fun s _ => decide_eq_decide.mpr (by have := antitone_nat_of_succ_le (gap_antitone x hx) (Nat.zero_le s); omega))
theorem vv_one_of_nonempty (x : Finset (Fin n)) (hx : 2 * x.card < n) (hne : x.Nonempty) :
    vv x 1 = ((List.range n).filter fun s => decide (gap (MMN.word x) s = nuV x)).length := by
  refine vv_one_of_pos x hx (Nat.pos_of_ne_zero fun hzero => ?_)
  change gap (MMN.word x) 0 = 0 at hzero
  obtain ⟨he, hp⟩ := isPart_psiX x hx
  have := hp.2.2
  simp [he, Vl, hzero] at this
  grind
end MMN.Part
