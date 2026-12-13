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
  simp only [seg, List.length_take, List.length_drop]
  omega

theorem children_short (D : List Bool) (hD : IsDyck D) (hne : D ≠ []) :
    ∀ oE ∈ children D, oE.2.length < D.length := by
  intro oE ho
  have hlen : 0 < D.length := List.length_pos_iff.mpr hne
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at ho
  rcases ho with (ho | ho) | rfl
  · obtain ⟨⟨a,b⟩, hab, rfl⟩ := ho
    simp only [seg, List.length_take, List.length_drop]
    omega
  · obtain ⟨⟨a,b⟩, hab, rfl⟩ := ho
    simp only [List.length_map, seg, List.length_take, List.length_drop]
    omega
  · dsimp
    have hp : 0 < peak D := by
      have hh := peak_spec D
      have hH := maxH_pos hD hne
      by_contra h
      have hz : peak D = 0 := by omega
      rw [hz, hAt_zero] at hh
      omega
    simp only [List.length_map, seg, List.length_take, List.length_drop]
    omega

theorem lastUp_strict (l : List Bool) {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (hH : m ≤ maxH l) : lastUp l k < lastUp l m := by
  have hs := lastUp_spec l hk (by omega : k ≤ maxH l)
  have hs' := lastUp_spec l (by omega : 1 ≤ m) hH
  have ht := hAt_step l (lastUp l k) (by have := (peak_spec l).1; omega) false
  rw [hs.2.1] at ht
  simp only [ite_true] at ht
  by_contra h
  rcases eq_or_lt_of_le (by omega : lastUp l m ≤ lastUp l k) with he | he
  · rw [he] at hs'
    have := hs'.2.2.1; have := hs.2.2.1; omega
  · have := lastUp_floor l (by omega : 1 ≤ m) hH
      (by omega : lastUp l m+1 ≤ lastUp l k) (by omega)
    have := hs.2.2.1
    omega

theorem lastDown_strict (l : List Bool) (hl : ht l = 0) {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k < m) (hH : m ≤ maxH l) : lastDown l m < lastDown l k := by
  have hs := lastDown_spec l hl hk (by omega : k ≤ maxH l)
  have hs' := lastDown_spec l hl (by omega : 1 ≤ m) hH
  by_contra h
  rcases eq_or_lt_of_le (by omega : lastDown l k ≤ lastDown l m) with he | he
  · rw [he] at hs
    have := hs.2.2.2.1; have := hs'.2.2.2.1; omega
  · have := lastDown_ceiling l hl hk (by omega : k ≤ maxH l)
      (by omega : lastDown l k+1 ≤ lastDown l m) hs'.2.1.le
    have := hs'.2.2.2.1
    omega

theorem ups_pairwise (l : List Bool) : (ups l).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [ups, List.length_map, List.length_range] at hi hj
  simp only [ups, List.getElem_map, List.getElem_range]
  exact lastUp_strict l (by omega) (by omega) (by omega)

theorem dns_pairwise (l : List Bool) (hl : ht l = 0) : (dns l).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [dns, List.length_map, List.length_reverse, List.length_range] at hi hj
  simp only [dns, List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
  exact lastDown_strict l hl (by omega) (by omega) (by omega)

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
  simp only [ups, List.head?_map, List.head?_eq_getElem?]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp

theorem ups_last (l : List Bool) (hH : 1 ≤ maxH l) :
    (ups l).getLast? = some (lastUp l (maxH l)) := by
  simp only [ups, List.getLast?_map, List.getLast?_range]
  rw [if_neg (by omega)]
  simp only [Option.map_some]
  congr 2
  omega

theorem dns_last (l : List Bool) (hH : 1 ≤ maxH l) :
    (dns l).getLast? = some (lastDown l 1) := by
  simp only [dns, List.getLast?_map, List.getLast?_reverse, List.head?_eq_getElem?]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp

end MMN.Glider
