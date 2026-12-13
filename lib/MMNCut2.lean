import MMNCut
import KneserFactor

/-!
# Cut form of a Kneser vertex (node N4 of the H1 blueprint, Finset part)

Reference: T. Merino, T. Mütze, Namrata, "Kneser graphs are Hamiltonian", arXiv:2212.03918, Sec. 2–3.

For `x : Finset (Fin n)`, `2|x| < n`, and a position `c ∉ x ∪ f x` (an unmatched zero), the bit
word of `x` read from `c` is `0 D₁ 0 D₂ ⋯` with Dyck words `D_m`, and the word of `f x` read from `c`
is `0 D̄₁ 0 D̄₂ ⋯` (`cut_exists`). Consequence: the soliton content is a cycle invariant
(`Q_word_fac`).
-/

namespace MMN

open Finset KneserFactor KneserW Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- The bit word of a vertex. -/
def word (x : Finset (Fin n)) : List Bool := List.ofFn fun j : Fin n => decide (j ∈ x)

/-- The pair word read from position `c`. -/
noncomputable def pt (x : Finset (Fin n)) (c : Fin n) (s : ℕ) : Bool × Bool :=
  (decide (c + (s : Fin n) ∈ x), decide (c + (s : Fin n) ∈ fac x))

noncomputable def cutL (x : Finset (Fin n)) (c : Fin n) : List (Bool × Bool) := List.ofFn fun t : Fin n => pt x c t.val

/-- Offset of `j` from `c`. -/
def off (c j : Fin n) : ℕ := (j - c).val

theorem add_off (c j : Fin n) : c + ((off c j : ℕ) : Fin n) = j := by
  simp only [off, Fin.cast_val_eq_self]; ring

theorem off_add {c : Fin n} {s : ℕ} (hs : s < n) : off c (c + (s : Fin n)) = s := by
  simp only [off, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hs]

theorem off_lt (c j : Fin n) : off c j < n := (j - c).isLt

section Window

variable (x : Finset (Fin n)) (hx : 2 * x.card < n) (c : Fin n) (hcx : c ∉ x) (hcf : c ∉ fac x)
include hx hcx hcf

theorem window_mem (i : Fin n) (hi : i ∈ x) (e : ℕ) (he : e < ret x i) : i + (e : Fin n) ≠ c := by
  intro h
  by_cases hm : i + (e : Fin n) ∈ x
  · exact hcx (h ▸ hm)
  · exact hcf (h ▸ mem_fac_of_window x hx i hi e he hm)

/-- A balanced window starting in `x` does not pass the unmatched zero `c`. -/
theorem window_off (i : Fin n) (hi : i ∈ x) (e : ℕ) (he : e < ret x i) :
    off c i + e < n ∧ off c (i + (e : Fin n)) = off c i + e := by
  have hlt : off c i + e < n := by
    by_contra hge
    push_neg at hge
    have hoi := off_lt c i
    have he' : n - off c i < ret x i := by omega
    apply window_mem x hx c hcx hcf i hi (n - off c i) he'
    rw [show i + ((n - off c i : ℕ) : Fin n) = c + ((off c i + (n - off c i) : ℕ) : Fin n) by
      rw [Nat.cast_add, ← add_assoc, add_off], Nat.add_sub_cancel' hoi.le, Fin.natCast_self, add_zero]
  refine ⟨hlt, ?_⟩
  have : i + (e : Fin n) = c + ((off c i + e : ℕ) : Fin n) := by
    rw [Nat.cast_add, ← add_assoc, add_off]
  rw [this, off_add hlt]

theorem off_mate (i : Fin n) (hi : i ∈ x) :
    off c (mate x i) = off c i + (ret x i - 1) ∧ off c i < off c (mate x i) := by
  have h2 := (ret_spec x hx i hi).1
  have := window_off x hx c hcx hcf i hi (ret x i - 1) (by omega)
  refine ⟨this.2, ?_⟩
  rw [mate, this.2]; omega

end Window

/-- Number of elements of `y` among the first `t` positions read from `c`. -/
def cnt (y : Finset (Fin n)) (c : Fin n) (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun s : ℕ => c + (s : Fin n) ∈ y).card

theorem cnt_succ (y : Finset (Fin n)) (c : Fin n) (t : ℕ) :
    cnt y c (t + 1) = cnt y c t + if c + (t : Fin n) ∈ y then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem hsum_take (x : Finset (Fin n)) (hx : 2 * x.card < n) (c : Fin n) :
    ∀ t, t ≤ n → hsum ((cutL x c).take t) = (cnt x c t : ℤ) - cnt (fac x) c t
  | 0, _ => by simp [cnt]
  | t + 1, ht => by
    have hlen : t < (cutL x c).length := by simp [cutL]; omega
    rw [List.take_succ_eq_append_getElem hlen, hsum_append, hsum_take x hx c t (by omega),
      cnt_succ, cnt_succ]
    have hd : ¬ (c + (t : Fin n) ∈ x ∧ c + (t : Fin n) ∈ fac x) := fun h =>
      Finset.disjoint_left.mp (disjoint_fac x hx) h.1 h.2
    simp only [cutL, List.getElem_ofFn, pt, hsum_cons, hsum_nil, decide_eq_true_eq]
    by_cases h1 : c + (t : Fin n) ∈ x
    · have h2 : c + (t : Fin n) ∉ fac x := fun h => hd ⟨h1, h⟩
      simp [h1, h2]; ring
    · by_cases h2 : c + (t : Fin n) ∈ fac x <;> simp [h1, h2] <;> ring

theorem word_rotate (c : Fin n) (y : Finset (Fin n)) :
    (word y).rotate c.val = List.ofFn fun t : Fin n => decide (c + ((t.val : ℕ) : Fin n) ∈ y) := by
  apply List.ext_getElem (by simp [word])
  intro k h1 h2
  have hk : k < n := by simpa using h2
  simp only [List.getElem_rotate, word, List.getElem_ofFn, List.length_ofFn]
  congr 2
  ext
  simp only [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hk]
  rw [Nat.add_comm]

section Counts

variable (x : Finset (Fin n)) (hx : 2 * x.card < n) (c : Fin n) (hcx : c ∉ x) (hcf : c ∉ fac x)
include hx hcx hcf

theorem cnt_fac_le (t : ℕ) (ht : t ≤ n) : cnt (fac x) c t ≤ cnt x c t := by
  classical
  let D := (Finset.range t).filter fun s : ℕ => c + (s : Fin n) ∈ x ∧ off c (mate x (c + (s : Fin n))) < t
  have h1 : cnt (fac x) c t ≤ D.card := by
    apply card_le_card_of_surjOn (fun s : ℕ => off c (mate x (c + (s : Fin n))))
    intro s' hs'
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hs'
    obtain ⟨hs't, hs'f⟩ := hs'
    obtain ⟨i, hi, hmi⟩ : ∃ i ∈ x, mate x i = c + (s' : Fin n) := by
      simpa [fac] using hs'f
    have hs'n : s' < n := by omega
    have hom := (off_mate x hx c hcx hcf i hi).2
    rw [hmi, off_add hs'n] at hom
    refine ⟨off c i, ?_, ?_⟩
    · simp only [coe_filter, mem_range, Set.mem_setOf_eq, D, add_off]
      refine ⟨by omega, hi, ?_⟩
      rw [hmi, off_add hs'n]; exact hs't
    · simp only [add_off, hmi, off_add hs'n]
  have h2 : D.card ≤ cnt x c t := card_le_card (fun s hs => by
    simp only [D, mem_filter] at hs; simp only [cnt, mem_filter]; exact ⟨hs.1, hs.2.1⟩)
  omega

theorem cnt_le_fac (t : ℕ) (ht : t ≤ n)
    (hsep : t = n ∨ (c + (t : Fin n) ∉ x ∧ c + (t : Fin n) ∉ fac x)) :
    cnt x c t ≤ cnt (fac x) c t := by
  classical
  apply card_le_card_of_injOn (fun s : ℕ => off c (mate x (c + (s : Fin n))))
  · intro s hs
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hs ⊢
    obtain ⟨hst, hsx⟩ := hs
    have hsn : s < n := by omega
    have hom := (off_mate x hx c hcx hcf _ hsx).1
    rw [off_add hsn] at hom
    refine ⟨?_, by rw [add_off]; exact mem_image_of_mem _ hsx⟩
    rcases hsep with rfl | ⟨h1, h2⟩
    · exact off_lt _ _
    · by_contra hge; push_neg at hge
      have h2r := (ret_spec x hx _ hsx).1
      have he : t - s < ret x (c + (s : Fin n)) := by omega
      apply window_mem x hx c hcx hcf _ hsx (t - s) he |> fun hne => ?_
      by_cases hm : c + (s : Fin n) + ((t - s : ℕ) : Fin n) ∈ x
      · apply h1
        rwa [show c + (s : Fin n) + ((t - s : ℕ) : Fin n) = c + (t : Fin n) by
          rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]] at hm
      · have := mem_fac_of_window x hx _ hsx (t - s) he hm
        apply h2
        rwa [show c + (s : Fin n) + ((t - s : ℕ) : Fin n) = c + (t : Fin n) by
          rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]] at this
  · intro s hs s' hs' h
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hs hs'
    have h' : mate x (c + (s : Fin n)) = mate x (c + (s' : Fin n)) := by
      rw [← add_off c (mate x _), ← add_off c (mate x (c + (s' : Fin n)))]
      exact congrArg (fun m : ℕ => c + (m : Fin n)) h
    have := mate_injOn x hx hs.2 hs'.2 h'
    have := congrArg (off c) this
    rwa [off_add (by omega), off_add (by omega)] at this

theorem cutOK : CutOK (cutL x c) := by
  have hlen : (cutL x c).length = n := by simp [cutL]
  refine ⟨fun q hq => ?_, fun P S h => ?_, fun P S h => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
    simp only [pt, decide_eq_true_eq]
    exact fun h => Finset.disjoint_left.mp (disjoint_fac x hx) h.1 h.2
  · have hP : P = (cutL x c).take P.length := by rw [h]; simp
    have hl : P.length ≤ n := by rw [← hlen, h]; simp
    rw [hP, hsum_take x hx c _ hl]
    have := cnt_fac_le x hx c hcx hcf P.length hl; omega
  · have hP : P = (cutL x c).take P.length := by rw [h]; simp
    have hl : P.length < n := by rw [← hlen, h]; simp
    have hget : (cutL x c)[P.length]'(by omega) = (false, false) := by simp [h]
    simp only [cutL, List.getElem_ofFn, pt, Prod.mk.injEq, decide_eq_false_iff_not] at hget
    rw [hP, hsum_take x hx c _ hl.le]
    have := cnt_fac_le x hx c hcx hcf P.length hl.le
    have := cnt_le_fac x hx c hcx hcf P.length hl.le (Or.inr hget); omega
  · have : cutL x c = (cutL x c).take n := (List.take_of_length_le (by rw [hlen])).symm
    rw [this, hsum_take x hx c n le_rfl]
    have := cnt_fac_le x hx c hcx hcf n le_rfl
    have := cnt_le_fac x hx c hcx hcf n le_rfl (Or.inl rfl); omega

/-- **Cut form of a vertex and of its image.** -/
theorem cut_exists : ∃ Ds : List (List Bool), Ds ≠ [] ∧ (∀ D ∈ Ds, IsDyck D) ∧
    (word x).rotate c.val = xU Ds ∧ (word (fac x)).rotate c.val = fU Ds := by
  have hhead : (cutL x c).head? = some (false, false) := by
    have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [List.head?_eq_getElem?, cutL, List.getElem?_ofFn]
    simp [hn0, pt, hcx, hcf]
  obtain ⟨Ds, hne, hD, h1, h2⟩ := cut_form (cutL x c) hhead (cutOK x hx c hcx hcf)
  refine ⟨Ds, hne, hD, ?_, ?_⟩
  · rw [word_rotate c, ← h1, cutL, List.map_ofFn]; rfl
  · rw [word_rotate c, ← h2, cutL, List.map_ofFn]; rfl

end Counts

theorem exists_unmatched (x : Finset (Fin n)) (hx : 2 * x.card < n) : ∃ c, c ∉ x ∧ c ∉ fac x := by
  classical
  by_contra h
  push_neg at h
  have : (univ : Finset (Fin n)) ⊆ x ∪ fac x := fun c _ => by
    by_cases hc : c ∈ x
    · exact mem_union_left _ hc
    · exact mem_union_right _ (h c hc)
  have h1 := card_le_card this
  have h2 := card_union_le x (fac x)
  rw [card_univ, Fintype.card_fin, card_fac x hx] at *
  omega

/-- **The soliton content is a cycle invariant**: `Q s (word (f x)) = Q s (word x)`. -/
theorem Q_word_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (s : ℕ) :
    Q s (word (fac x)) = Q s (word x) := by
  obtain ⟨c, hcx, hcf⟩ := exists_unmatched x hx
  obtain ⟨Ds, hne, hD, h1, h2⟩ := cut_exists x hx c hcx hcf
  rw [Q_isRotated s (⟨c.val, rfl⟩ : word (fac x) ~r (word (fac x)).rotate c.val),
    Q_isRotated s (⟨c.val, rfl⟩ : word x ~r (word x).rotate c.val), h1, h2, Q_fU s Ds hne hD]

end MMN
