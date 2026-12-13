import MMNFinalBasic

/-! Endpoint uniqueness, including the supplementary single-block connectors. -/
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem alpha_not_pat (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : ∃ i, Pat i p x) (j : ℕ) : ¬ Pat j p (alpha p x) := by
  obtain ⟨v, hv⟩ := alpha_selected_rel p x hn hx
  exact img_not_dom _ j v p x _ hn hv

theorem alpha_inj (p : Fin n) (x x' : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (hx : ∃ i, Pat i p x) (hx' : ∃ i, Pat i p x')
    (he : alpha p x = alpha p x') : x = x' := by
  obtain ⟨v, hv⟩ := alpha_selected_rel p x hn hx
  obtain ⟨v', hv'⟩ := alpha_selected_rel p x' hn' hx'
  rw [← he] at hv'
  have hi := img_disjoint _ _ v v' p x x' _ hn hn' hv hv'
  rw [← hi] at hv'
  exact rule_inj _ v v' p x x' _ hn hn' hv hv'

/-- Generic reduction of a list of disjoint pairs to endpoint uniqueness. -/
theorem nodup_pairs {α : Type*} (L : List (α × α)) (hL : L.Nodup)
    (hself : ∀ q ∈ L, q.1 ≠ q.2)
    (hcross : ∀ q ∈ L, ∀ q' ∈ L, q ≠ q' → List.Disjoint [q.1,q.2] [q'.1,q'.2]) :
    (L.flatMap fun q => [q.1,q.2]).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro q hq
    simpa using hself q hq
  · exact hL.pairwise_of_forall_ne hcross

theorem U_endpoints_nodup {k : ℕ} (hn : 2 * k + 3 ≤ n) (p : Fin n) :
    ((U k p).flatMap fun q => [q.1,q.2]).Nodup := by
  classical
  apply nodup_pairs
  · exact Finset.nodup_toList _
  · intro q hq he
    obtain ⟨hx, hy⟩ := (mem_U p q).mp hq
    have hn' : 2 * q.1.1.card + 3 ≤ n := by simpa only [q.1.2] using hn
    obtain ⟨i,hi⟩ := hx
    have hval := congrArg Subtype.val he
    rw [hy] at hval
    exact alpha_not_pat p q.1.1 hn' ⟨i,hi⟩ i (hval ▸ hi)
  · intro q hq q' hq' hne z hz hz'
    obtain ⟨hx,hy⟩ := (mem_U p q).mp hq
    obtain ⟨hx',hy'⟩ := (mem_U p q').mp hq'
    have hn1 : 2 * q.1.1.card + 3 ≤ n := by simpa only [q.1.2] using hn
    have hn2 : 2 * q'.1.1.card + 3 ≤ n := by simpa only [q'.1.2] using hn
    have hsrc (he : q.1 = q'.1) : False := by
      apply hne
      apply Prod.ext he
      apply Subtype.ext
      rw [hy, hy', he]
    have hxy (he : q.1 = q'.2) : False := by
      obtain ⟨i,hi⟩ := hx
      apply alpha_not_pat p q'.1.1 hn2 hx' i
      rw [← hy', ← he]
      exact hi
    have hyx (he : q.2 = q'.1) : False := by
      obtain ⟨i,hi⟩ := hx'
      apply alpha_not_pat p q.1.1 hn1 hx i
      rw [← hy, he]
      exact hi
    have himg (he : q.2 = q'.2) : False := by
      apply hsrc
      apply Subtype.ext
      apply alpha_inj p q.1.1 q'.1.1 hn1 hn2 hx hx'
      rw [← hy, ← hy', he]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with he | he
    · exact hsrc he
    · exact hxy he
    · exact hyx he
    · exact himg he

/-- A nonempty proper cyclic interval has a unique first position. -/
theorem sBlock_start {k a b : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (he : MMN.sBlock n k a = MMN.sBlock n k b) : (a : Fin n) = (b : Fin n) := by
  have hmem : (a : Fin n) ∈ MMN.sBlock n k b := by
    rw [← he]
    simpa using (MMN.mem_sBlock (n := n) (k := k) (i := a) (m := 0) (by omega) (by omega)).mpr hk
  obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp hmem
  have htk : t < k := Finset.mem_range.mp ht
  by_cases ht0 : t = 0
  · simpa only [ht0, Nat.add_zero] using hta.symm
  have hprev : ((a + (n-1) : ℕ) : Fin n) ∈ MMN.sBlock n k a := by
    rw [he]
    apply Finset.mem_image.mpr
    refine ⟨t-1, Finset.mem_range.mpr (by omega), ?_⟩
    have hpa : ((a + (n-1) : ℕ) : Fin n) = (a : Fin n) - 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n)]
      simp [sub_eq_add_neg]
    rw [hpa, ← hta, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ t)]
    ring
  have hh := (MMN.mem_sBlock (n := n) (k := k) (i := a) (m := n-1)
    (by omega) (by omega)).mp hprev
  omega

/-- Offsets occupied by S_r lie strictly beyond the interval permitted by T10.4. -/
theorem outside_range {k : ℕ} (hn : 2 * k + 3 ≤ n) (p : Fin n) (e : ℕ) (he : e < 2*k) :
    ¬ ∃ j < n - 2*k, ((p.val + 2 + j : ℕ) : Fin n) =
      ((p.val + (n-2*k) + 2 + e : ℕ) : Fin n) := by
  rintro ⟨j,hj,hcast⟩
  have hc : ((p.val + 2 + j : ℕ) : Fin n) =
      ((p.val + 2 + ((n-2*k)+e) : ℕ) : Fin n) := by
    convert hcast using 1 <;> congr 1 <;> omega
  have hh := (MMN.natCast_add_eq_iff (n := n) (i := p.val+2)
    (t := j) (m := (n-2*k)+e) (by omega) (by omega)).mp hc
  omega

theorem sBlock_not_endpoint {k : ℕ} (hk : 1 ≤ k) (hn : 2*k+3 ≤ n)
    (p : Fin n) (e : ℕ) (he : e < 2*k) (q : MMN.V n k × MMN.V n k) (hq : q ∈ U k p) :
    q.1.1 ≠ MMN.sBlock n k (p.val+(n-2*k)+2+e) ∧
      q.2.1 ≠ MMN.sBlock n k (p.val+(n-2*k)+2+e) := by
  obtain ⟨hx,hy⟩ := (mem_U p q).mp hq
  have hn' : 2 * q.1.1.card + 3 ≤ n := by simpa only [q.1.2] using hn
  constructor
  · intro h
    apply outside_range hn p e he
    apply sBlock_range k _ hk hn p
    exact Or.inl (h ▸ hx)
  · intro h
    obtain ⟨v,hv⟩ := alpha_selected_rel p q.1.1 hn' hx
    apply outside_range hn p e he
    apply sBlock_range k _ hk hn p
    exact Or.inr ⟨ruleOf p q.1.1, v, q.1.1, q.1.2, (hy.symm.trans h) ▸ hv⟩

/-- The two bands of offsets used by the supplementary connectors. -/
def offsets (n k : ℕ) : List ℕ :=
  (List.range (Nat.gcd n k - 1)).flatMap fun j => [j,j+k+1]

theorem offsets_bound {k : ℕ} (hk : 1 ≤ k) (e : ℕ) (he : e ∈ offsets n k) : e < 2*k := by
  have hg := Nat.gcd_le_right n (by omega : 0 < k)
  obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp he
  have hj' := List.mem_range.mp hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  omega

theorem offsets_nodup {k : ℕ} (hk : 1 ≤ k) : (offsets n k).Nodup := by
  have hg := Nat.gcd_le_right n (by omega : 0 < k)
  apply List.nodup_flatMap.mpr
  constructor
  · intro j hj
    simp; omega
  · apply List.nodup_range.pairwise_of_forall_ne
    intro a ha b hb hab z hz hz'
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
    omega

theorem sv_offsets_nodup {k : ℕ} (hk : 1 ≤ k) (hn : 2*k+3 ≤ n) (r : ℕ) :
    ((offsets n k).map (MMN.sv n k (by omega) ∘ (r + ·))).Nodup := by
  apply (offsets_nodup (n := n) hk).map_on
  intro a ha b hb he
  have ha' := offsets_bound hk a ha
  have hb' := offsets_bound hk b hb
  have hc := sBlock_start hk (by omega : k < n) (congrArg Subtype.val he)
  exact (MMN.natCast_add_eq_iff (n := n) (i := r) (by omega) (by omega)).mp hc

theorem supplementary_endpoints {k : ℕ} (hkn : k ≤ n) (r : ℕ) :
    (((List.range (Nat.gcd n k - 1)).map fun j =>
      (MMN.sv n k hkn (r+j), MMN.sv n k hkn (r+j+k+1))).flatMap fun q => [q.1,q.2]) =
      (offsets n k).map (MMN.sv n k hkn ∘ (r + ·)) := by
  simp [offsets, List.flatMap_map, List.map_flatMap, Function.comp_def, Nat.add_assoc]

/-- T12.3; every remaining dependency is an explicit N10 disjointness statement. -/
theorem U_nodup {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n) (p : Fin n) :
    ((U k p ++ (List.range (Nat.gcd n k - 1)).map fun j =>
        (MMN.sv n k (by omega) (p.val + (n - 2 * k) + 2 + j),
          MMN.sv n k (by omega) (p.val + (n - 2 * k) + 2 + j + k + 1))).flatMap
        fun q => [q.1, q.2]).Nodup := by
  rw [List.flatMap_append, supplementary_endpoints]
  apply List.nodup_append'.mpr
  refine ⟨U_endpoints_nodup hn p, sv_offsets_nodup hk hn _, ?_⟩
  intro z hz hz'
  obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨e,he,hz'⟩ := List.mem_map.mp hz'
  have hb := offsets_bound hk e he
  obtain ⟨h1,h2⟩ := sBlock_not_endpoint hk hn p e hb q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  have heq : z.1 = MMN.sBlock n k (p.val+(n-2*k)+2+e) :=
    (congrArg Subtype.val hz').symm
  rcases hz with rfl | rfl
  · exact h1 heq
  · exact h2 heq

end MMN.Final

#print axioms MMN.Final.U_nodup
