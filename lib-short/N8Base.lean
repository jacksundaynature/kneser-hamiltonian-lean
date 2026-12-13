import N8Bits
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem SlowBlock.speed_pos {x : Finset (Fin n)} {a : ℕ} {st : Fin n} (hx : 2 * x.card < n)
    (hs : SlowBlock x a st) : 0 < a := by
  obtain ⟨g, hg, hsp, -⟩ := hs
  have := (gliders_wf x hx g hg).2
  simp only [GlV.speed] at hsp
  omega
theorem stationary_base (x : Finset (Fin n)) (hx : 2 * x.card < n) (a : ℕ)
    (st : Fin n) (hs : SlowBlock x a st) (hi : st ∉ x)
    (h0 : hY (fac x) st = 0) : SlowBlock (fac x) a st := by
  have ha := hs.speed_pos hx
  rcases hs.bits hx ha with ⟨h, -⟩ | ⟨-, hA, hB⟩
  · exact absurd h hi
  exact baseMountain_slowBlock (fac x) (by rwa [card_fac x hx]) a ha st h0
    (fun j hj => (MMN.Flip.SlowBlock.matched hs hx j (by omega)).resolve_left (hA j hj))
    fun j hj hf => Finset.disjoint_left.mp (disjoint_fac x hx) (hB j hj) hf
end MMN.N8Step
