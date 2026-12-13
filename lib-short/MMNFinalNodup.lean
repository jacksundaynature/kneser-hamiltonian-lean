import MMNFinalBasic
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem alpha_not_pat (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : ∃ i, Pat i p x) (j : ℕ) : ¬ Pat j p (alpha p x) := let ⟨v, hv⟩ := alpha_selected_rel p x hn hx
img_not_dom _ j v p x _ hn hv
theorem alpha_inj (p : Fin n) (x x' : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (hx : ∃ i, Pat i p x) (hx' : ∃ i, Pat i p x')
    (he : alpha p x = alpha p x') : x = x' := by
  obtain ⟨v, hv⟩ := alpha_selected_rel p x hn hx
  obtain ⟨v', hv'⟩ := alpha_selected_rel p x' hn' hx'
  rw [← he] at hv'
  exact rule_inj _ v v' p x x' _ hn hn' hv (img_disjoint _ _ v v' p x x' _ hn hn' hv hv' ▸ hv')
theorem U_endpoints_nodup {k : ℕ} (hn : 2 * k + 3 ≤ n) (p : Fin n) :
    ((U k p).flatMap fun q => [q.1,q.2]).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun q hq => ?_, (Finset.nodup_toList _).pairwise_of_forall_ne ?_⟩
  · obtain ⟨⟨i, hi⟩, hy⟩ := (mem_U p q).mp hq
    have := alpha_not_pat p _ (hcn hn q.1) ⟨i, hi⟩ i
    grind
  · intro q hq q' hq' hne z hz hz'
    obtain ⟨⟨i, hi⟩, hy⟩ := (mem_U p q).mp hq
    obtain ⟨⟨j, hj⟩, hy'⟩ := (mem_U p q').mp hq'
    have := alpha_not_pat p _ (hcn hn q.1) ⟨i, hi⟩
    have := alpha_not_pat p _ (hcn hn q'.1) ⟨j, hj⟩
    have := alpha_inj p _ _ (hcn hn q.1) (hcn hn q'.1) ⟨i, hi⟩ ⟨j, hj⟩
    grind
theorem sBlock_start {k a b : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (he : MMN.sBlock n k a = MMN.sBlock n k b) : (a : Fin n) = (b : Fin n) := by
  have hmem : (a : Fin n) ∈ MMN.sBlock n k b := by
    rw [← he]
    simpa using (MMN.mem_sBlock (n := n) (k := k) (i := a) (m := 0) (by omega) (by omega)).mpr hk
  obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp hmem
  rcases t with _ | t
  · grind
  have := (MMN.mem_sBlock (n := n) (k := k) (i := a) (m := n-1) (by omega) (by omega)).mp (he ▸ Finset.mem_image.mpr ⟨t, by simp at ht ⊢; omega, by
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hta ⊢; rw [← hta]; simp; ring⟩)
  omega
theorem sBlock_not_endpoint {k : ℕ} (hk : 1 ≤ k) (hn : 2*k+3 ≤ n)
    (p : Fin n) (e : ℕ) (he : e < 2*k) (q : MMN.V n k × MMN.V n k) (hq : q ∈ U k p) :
    q.1.1 ≠ MMN.sBlock n k (p.val+(n-2*k)+2+e) ∧
      q.2.1 ≠ MMN.sBlock n k (p.val+(n-2*k)+2+e) := by
  obtain ⟨hx,hy⟩ := (mem_U p q).mp hq
  obtain ⟨v,hv⟩ := alpha_selected_rel p q.1.1 (hcn hn q.1) hx
  have H : ¬ ∃ j < n - 2*k, ((p.val + 2 + j : ℕ) : Fin n) = ((p.val + (n-2*k) + 2 + e : ℕ) : Fin n) := by
    rintro ⟨j,hj,hcast⟩
    have := (MMN.natCast_add_eq_iff (n := n) (i := p.val+2) (t := j) (m := (n-2*k)+e) (by omega) (by omega)).mp (by convert hcast using 2; omega)
    omega
  constructor <;> refine fun h => H (sBlock_range k _ hk hn p ?_) <;> grind
def offsets (n k : ℕ) : List ℕ :=
  (List.range (Nat.gcd n k - 1)).flatMap fun j => [j,j+k+1]
theorem offsets_bound {k : ℕ} (hk : 1 ≤ k) (e : ℕ) (he : e ∈ offsets n k) : e < 2*k := by
  have := Nat.gcd_le_right n (by omega : 0 < k)
  grind [offsets]
theorem supplementary_endpoints {k : ℕ} (hkn : k ≤ n) (r : ℕ) :
    (((List.range (Nat.gcd n k - 1)).map fun j =>
      (MMN.sv n k hkn (r+j), MMN.sv n k hkn (r+j+k+1))).flatMap fun q => [q.1,q.2]) =
      (offsets n k).map (MMN.sv n k hkn ∘ (r + ·)) := by
  simp [offsets, List.flatMap_map, List.map_flatMap, Function.comp_def, Nat.add_assoc]
theorem U_nodup {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n) (p : Fin n) :
    ((U k p ++ (List.range (Nat.gcd n k - 1)).map fun j =>
        (MMN.sv n k (by omega) (p.val + (n - 2 * k) + 2 + j),
          MMN.sv n k (by omega) (p.val + (n - 2 * k) + 2 + j + k + 1))).flatMap
        fun q => [q.1, q.2]).Nodup := by
  have := Nat.gcd_le_right n (by omega : 0 < k)
  rw [List.flatMap_append, supplementary_endpoints]
  refine List.nodup_append'.mpr ⟨U_endpoints_nodup hn p, List.nodup_flatMap.mpr ⟨by grind, List.nodup_range.pairwise_of_forall_ne fun a ha b hb hab z hz hz' => by grind⟩ |>.map_on fun a ha b hb he =>
    have := offsets_bound hk a ha
    have := offsets_bound hk b hb
    (MMN.natCast_add_eq_iff (n := n) (by omega) (by omega)).mp (sBlock_start hk (by omega) (congrArg Subtype.val he)), fun z hz hz' => ?_⟩
  obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz'
  have := sBlock_not_endpoint hk hn p e (offsets_bound hk e he) q hq
  grind [MMN.sv]
end MMN.Final
