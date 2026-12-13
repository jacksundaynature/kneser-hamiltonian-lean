import MMNGliderPrimitive
import MMNGlider
namespace MMN.Glider
open KneserW
def ups (l : List Bool) : List ℕ := (List.range (maxH l)).map fun j => lastUp l (j+1)
def dns (l : List Bool) : List ℕ := (List.range (maxH l)).reverse.map fun j => lastDown l (j+1)
def children (l : List Bool) : List (ℕ × List Bool) :=
  ((ups l).zip (ups l).tail).map (fun ab => (ab.1+1, seg l (ab.1+1) ab.2)) ++
  ((dns l).zip (dns l).tail).map (fun ab => (ab.1+1, (seg l (ab.1+1) ab.2).map not)) ++
  [(peak l, (seg l (peak l) ((dns l).headD 0)).map not)]
def positions (gs : List Gl) : List ℕ := gs.flatMap fun g => g.A ++ g.B
theorem gammaF_succ (f : ℕ) (D : List Bool) : gammaF (f+1) D =
    (hills D).flatMap (fun oh =>
      (⟨ups oh.2, dns oh.2⟩ :: ((children oh.2).flatMap fun oE =>
        (gammaF f oE.2).map (Gl.shift oE.1))).map (Gl.shift oh.1)) := by
  simp [gammaF, children, ups, dns, List.flatMap_append, List.flatMap_map]
theorem children_dyck (D : List Bool) (hD : IsDyck D) (hne : D ≠ []) :
    ∀ oE ∈ children D, IsDyck oE.2 := by
  intro oE ho
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at ho
  rcases ho with (ho | ho) | rfl
  · obtain ⟨⟨a,b⟩, hab, rfl⟩ := ho
    obtain ⟨k,hk,hH,rfl,rfl⟩ := up_pair hab
    exact bulge_dyck D hk hH
  · obtain ⟨⟨a,b⟩, hab, rfl⟩ := ho
    obtain ⟨k,hk,hH,rfl,rfl⟩ := down_pair hab
    exact dent_dyck D hD.1 hk hH
  · dsimp
    rw [show (dns D).headD 0 = lastDown D (maxH D) from down_head D (maxH_pos hD hne)]
    exact top_dyck D hD.1 (maxH_pos hD hne)
theorem length_seg (D : List Bool) (a : ℕ) {b : ℕ} (hb : b ≤ D.length) :
    (seg D a b).length = b-a := by
  simp [seg]; omega
theorem children_short (D : List Bool) (hD : IsDyck D) (hne : D ≠ []) :
    ∀ oE ∈ children D, oE.2.length < D.length := by
  intro oE ho
  have := List.length_pos_iff.2 hne
  have := peak_pos D (maxH_pos hD hne)
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at ho
  rcases ho with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl <;> simp [seg] <;> omega
theorem ups_pairwise (l : List Bool) : (ups l).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.2 fun i j hi hj hij => by
    simp [ups] at hi hj ⊢; exact lastUp_strict l (by omega) (by omega) (by omega)
theorem dns_pairwise (l : List Bool) (hl : ht l = 0) : (dns l).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.2 fun i j hi hj hij => by
    simp [dns] at hi hj ⊢; exact lastDown_strict l hl (by omega) (by omega) (by omega)
theorem roots_pairwise (l : List Bool) (hl : ht l = 0) : (ups l ++ dns l).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨ups_pairwise l, dns_pairwise l hl, ?_⟩
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  simp only [List.mem_range] at hi
  simp only [List.mem_reverse, List.mem_range] at hj
  have ha := lastUp_spec l (by omega : 1 ≤ i+1) (by omega : i+1 ≤ maxH l)
  have hb := lastDown_spec l hl (by omega : 1 ≤ j+1) (by omega : j+1 ≤ maxH l)
  omega
theorem ups_head (l : List Bool) (hH : 1 ≤ maxH l) :
    (ups l).head? = some (lastUp l 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hH
  simp [ups, hm, List.range_succ_eq_map]
theorem ups_last (l : List Bool) (hH : 1 ≤ maxH l) :
    (ups l).getLast? = some (lastUp l (maxH l)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hH
  simp [ups, hm, List.range_succ]
theorem dns_last (l : List Bool) (hH : 1 ≤ maxH l) :
    (dns l).getLast? = some (lastDown l 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hH
  simp [dns, hm, List.range_succ_eq_map]
end MMN.Glider
