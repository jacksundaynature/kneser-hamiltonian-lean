import MMNGliderReassemble
import MMNGliderExtract

namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing

/-- One primitive hill contributes its root speed and the masses of all child words. -/
theorem hill_mass (D : List Bool) (hD : IsDyck D) (hne : D≠[])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) (s : ℕ) :
    bq s D = maxH D-s + ((children D).map fun oE => bq s oE.2).sum := by
  have hd := gapWords_dyck D hD hne
  have hh := bq_frame s (upWords D) (downWords D)
    (by rw [upWords_length,downWords_length]) hd.1 hd.2
    (upWords_slope D) (downWords_slope D hD hne hpr)
  rw [gapWords_reassemble D hD hne hpr,upWords_length,add_assoc,
    gapWords_sum D (maxH_pos hD hne) s] at hh
  exact hh

/-- T7.3: the original Dyck-word VW target. -/
theorem gamma_VW (D : List Bool) (hD : IsDyck D) (s : ℕ) :
    ((gamma D).filter fun g => decide (s < g.speed)).length = bq s D - bq (s + 1) D :=
  gamma_VW_of_hill_identity hill_mass D hD s

/-- T7.5: the original vertex-level VW target. -/
theorem gliders_VW {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2 * x.card < n) (s : ℕ) :
    ((gliders x).filter fun g => decide (s < g.speed)).length = Q s (word x) - Q (s + 1) (word x) := by
  apply gliders_VW_of_block_identities x ?_ (block_Q x hx) s
  intro D hD t
  obtain ⟨oD,hoD,rfl⟩ := List.mem_map.mp hD
  exact gamma_VW oD.2 (cut_blocks_dyck x hx oD hoD) t

#print axioms hill_mass
#print axioms gamma_VW
#print axioms gliders_VW
end MMN.Glider
