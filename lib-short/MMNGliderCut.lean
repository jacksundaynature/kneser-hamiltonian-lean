import MMNGliderVertexPartition
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
theorem xU_append (P S : List (List Bool)) : xU (P++S) = xU P ++ xU S := by
  simp [xU]
theorem nonblock_split (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D)
    (t : ℕ) (ht : t < (xU Ds).length) (hn : t ∉ blockIndices (xU Ds)) :
    ∃ P S, Ds = P++S ∧ S ≠ [] ∧ t = (xU P).length := by
  induction Ds generalizing t with
  | nil => simp [xU] at ht
  | cons D Ds ih =>
    simp at hD
    rw [blockIndices_cons D Ds hD.1] at hn
    cases t with
    | zero => exact ⟨[],D::Ds,by simp,by simp,by simp [xU]⟩
    | succ t =>
      have hlt : D.length ≤ t := by
        by_contra h
        exact hn (List.mem_append_left _ (List.mem_map.2 ⟨t,List.mem_range.2 (by omega),by omega⟩))
      obtain ⟨P,S,hps,hs,he⟩ := ih hD.2 (t-D.length) (by simp [xU_cons] at ht; omega)
        fun hm => hn (List.mem_append_right _ (List.mem_map.2 ⟨t-D.length,hm,by omega⟩))
      exact ⟨D::P,S,by simp [hps],hs,by simp [xU_cons]; omega⟩
variable {n : ℕ} [NeZero n]
def atCut (L : List Bool) (c : Fin n) : List (List (Fin n) × List (Fin n)) :=
  (blocks L).flatMap fun oD => (gamma oD.2).map fun g =>
    (g.A.map (fun a => c + ((oD.1+a : ℕ) : Fin n)),
     g.B.map (fun b => c + ((oD.1+b : ℕ) : Fin n)))
def scanGliders : List (List Bool) → Fin n → List (List (Fin n) × List (Fin n))
  | [], _ => []
  | D::Ds, c =>
    (gamma D).map (fun g =>
      (g.A.map (fun a => c + ((1+a : ℕ) : Fin n)),
       g.B.map (fun b => c + ((1+b : ℕ) : Fin n)))) ++
      scanGliders Ds (c + ((D.length+1 : ℕ) : Fin n))
theorem atCut_xU (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (c : Fin n) :
    atCut (xU Ds) c = scanGliders Ds c := by
  induction Ds generalizing c with
  | nil => simp [atCut, blocks, xU, scanGliders]
  | cons D Ds ih =>
    simp at hD
    unfold atCut
    rw [blocks_xU_cons D Ds hD.1]
    simp only [List.flatMap_cons, List.flatMap_map, Function.comp_def, scanGliders]
    congr 1
    rw [← ih hD.2]
    exact List.flatMap_congr fun _ _ => List.map_congr_left fun _ _ => by
      congr 1 <;> exact List.map_congr_left fun _ _ => by push_cast; ring
theorem scanGliders_append (P S : List (List Bool)) (c : Fin n) :
    scanGliders (P++S) c = scanGliders P c ++
      scanGliders S (c + (((xU P).length : ℕ) : Fin n)) := by
  induction P generalizing c with
  | nil => simp [scanGliders, xU]
  | cons D P ih =>
    simp only [List.cons_append, scanGliders, ih, List.append_assoc]
    congr 2
    simp only [xU_cons, List.length_cons, List.length_append]
    push_cast
    ring
theorem word_rotate_offset (x : Finset (Fin n)) (c : Fin n) (t : ℕ) :
    ((word x).rotate c.val).rotate t = (word x).rotate (c+(t : Fin n)).val := by
  rw [List.rotate_rotate]
  have hl : (word x).length = n := by simp [word]
  rw [← List.rotate_mod _ (c.val+t), hl]
  congr 1
  simp [Fin.val_add, Fin.val_natCast, Nat.add_mod]
theorem gliders_cut_indep (x : Finset (Fin n)) (hx : 2 * x.card < n) (c : Fin n) (hc : c ∉ x)
    (hcf : c ∉ fac x) :
    ((blocks ((word x).rotate c.val)).flatMap fun oD =>
      (gamma oD.2).map fun g =>
        ((g.A.map fun a => c + ((oD.1 + a : ℕ) : Fin n)), g.B.map fun b => c + ((oD.1 + b : ℕ) : Fin n))).Perm
      ((gliders x).map fun g => (g.A, g.B)) := by
  obtain ⟨Ds,hne,hD,hword,hfac⟩ := cut_exists x hx (cut0 x) (cut0_spec x hx).1 (cut0_spec x hx).2
  let t := off (cut0 x) c
  have ht : t < n := off_lt _ _
  have hec : cut0 x + (t : Fin n) = c := add_off _ _
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  have hn : t ∉ blockIndices (xU Ds) := fun hm => by
    have hh := (blockIndices_mem Ds hD t).1 hm
    rw [← hword, ← hfac, word_rotate_getD x _ t ht,
      word_rotate_getD (fac x) _ t ht, hec] at hh
    simpa [hc,hcf] using hh.2
  obtain ⟨P,S,hps,hs,he⟩ := nonblock_split Ds hD t (by omega) hn
  subst hps
  have hcword : (word x).rotate c.val = xU (S++P) := by
    rw [← hec, ← word_rotate_offset, hword, he, xU_append,
      List.rotate_append_length_eq, xU_append]
  have hclose : c + (((xU S).length : ℕ) : Fin n) = cut0 x := by
    rw [xU_append, List.length_append] at hlen
    rw [← hec, he, add_assoc, ← Nat.cast_add, hlen, Fin.natCast_self, add_zero]
  change (atCut ((word x).rotate c.val) c).Perm _
  have hgl : (gliders x).map (fun g => (g.A,g.B)) =
      atCut ((word x).rotate (cut0 x).val) (cut0 x) := by
    simp [gliders, atCut, List.map_flatMap, List.map_map, Function.comp_def]
  rw [hgl, hcword, hword, atCut_xU (S++P) (fun D h => hD D (by simp at h ⊢; tauto)), atCut_xU _ hD,
    scanGliders_append, scanGliders_append, hclose, ← he, hec]
  exact List.perm_append_comm
end MMN.Glider
