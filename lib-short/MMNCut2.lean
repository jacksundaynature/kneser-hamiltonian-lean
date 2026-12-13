import MMNCut
import KneserFactor
namespace MMN
open Finset KneserFactor KneserW Fin.CommRing
variable {n : ℕ} [NeZero n]
def word (x : Finset (Fin n)) : List Bool := List.ofFn fun j : Fin n => decide (j ∈ x)
noncomputable def cutL (x : Finset (Fin n)) (c : Fin n) : List (Bool × Bool) :=
  List.ofFn fun t : Fin n => (decide (c + (t.val : Fin n) ∈ x), decide (c + (t.val : Fin n) ∈ fac x))
def off (c j : Fin n) : ℕ := (j - c).val
theorem add_off (c j : Fin n) : c + ((off c j : ℕ) : Fin n) = j := by
  simp only [off, Fin.cast_val_eq_self]; ring
theorem off_add {c : Fin n} {s : ℕ} (hs : s < n) : off c (c + (s : Fin n)) = s := by
  simp only [off, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hs]
theorem off_lt (c j : Fin n) : off c j < n := (j - c).isLt
theorem window_in (x : Finset (Fin n)) (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) (e : ℕ)
    (he : e < ret x i) : i + (e : Fin n) ∈ x ∨ i + (e : Fin n) ∈ fac x :=
  (em _).imp_right (mem_fac_of_window x hx i hi e he)
section Window
variable (x : Finset (Fin n)) (hx : 2 * x.card < n) (c : Fin n) (hcx : c ∉ x) (hcf : c ∉ fac x)
include hx hcx hcf
theorem window_off (i : Fin n) (hi : i ∈ x) (e : ℕ) (he : e < ret x i) :
    off c i + e < n ∧ off c (i + (e : Fin n)) = off c i + e := by
  have h : ∀ m : ℕ, i + (m : Fin n) = c + ((off c i + m : ℕ) : Fin n) := fun m => by
    rw [Nat.cast_add, ← add_assoc, add_off]
  have hlt : off c i + e < n := by
    by_contra
    have := off_lt c i
    have e := h (n - off c i)
    rw [Nat.add_sub_cancel' this.le, Fin.natCast_self, add_zero] at e
    exact (window_in x hx i hi _ (by omega)).elim (fun m => hcx (e ▸ m)) fun m => hcf (e ▸ m)
  exact ⟨hlt, by rw [h, off_add hlt]⟩
theorem off_mate (i : Fin n) (hi : i ∈ x) :
    off c (mate x i) = off c i + (ret x i - 1) ∧ off c i < off c (mate x i) := by
  have h2 := (ret_spec x hx i hi).1
  have := window_off x hx c hcx hcf i hi (ret x i - 1) (by omega)
  refine ⟨this.2, ?_⟩
  rw [mate, this.2]; omega
end Window
def cnt (y : Finset (Fin n)) (c : Fin n) (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun s : ℕ => c + (s : Fin n) ∈ y).card
theorem cnt_succ (y : Finset (Fin n)) (c : Fin n) (t : ℕ) :
    cnt y c (t + 1) = cnt y c t + if c + (t : Fin n) ∈ y then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, filter_insert]
  split_ifs <;> simp
theorem hsum_take (x : Finset (Fin n)) (hx : 2 * x.card < n) (c : Fin n) :
    ∀ t, t ≤ n → hsum ((cutL x c).take t) = (cnt x c t : ℤ) - cnt (fac x) c t
  | 0, _ => by simp [cnt]
  | t + 1, ht => by
    rw [List.take_succ_eq_append_getElem (by simp [cutL]; omega), hsum_append,
      hsum_take x hx c t (by omega), cnt_succ, cnt_succ]
    have : c + (t : Fin n) ∈ x → c + (t : Fin n) ∉ fac x := fun h => Finset.disjoint_left.mp (disjoint_fac x hx) h
    simp only [cutL, List.getElem_ofFn, hsum_cons, hsum_nil, decide_eq_true_eq]
    split_ifs <;> grind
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
  refine card_le_card_of_surjOn (fun s : ℕ => off c (mate x (c + (s : Fin n)))) fun s' hs' => ?_
  simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hs'
  obtain ⟨hs't, hs'f⟩ := hs'
  obtain ⟨i, hi, hmi⟩ : ∃ i ∈ x, mate x i = c + (s' : Fin n) := by simpa [fac] using hs'f
  have hom := (off_mate x hx c hcx hcf i hi).2
  rw [hmi, off_add (by omega)] at hom
  exact ⟨off c i, by simp [add_off, hi]; omega, by simp [add_off, hmi, off_add (show s' < n by omega)]⟩
theorem cnt_le_fac (t : ℕ) (ht : t ≤ n)
    (hsep : t = n ∨ (c + (t : Fin n) ∉ x ∧ c + (t : Fin n) ∉ fac x)) :
    cnt x c t ≤ cnt (fac x) c t := by
  classical
  refine card_le_card_of_injOn (fun s : ℕ => off c (mate x (c + (s : Fin n)))) (fun s hs => ?_)
    fun s hs s' hs' h => ?_
  · simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hs ⊢
    obtain ⟨hst, hsx⟩ := hs
    have hom := (off_mate x hx c hcx hcf _ hsx).1
    rw [off_add (by omega)] at hom
    refine ⟨?_, by rw [add_off]; exact mem_image_of_mem _ hsx⟩
    rcases hsep with rfl | ⟨h1, h2⟩
    · exact off_lt _ _
    by_contra
    have := (ret_spec x hx _ hsx).1
    have e : c + (s : Fin n) + ((t - s : ℕ) : Fin n) = c + (t : Fin n) := by
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
    exact (window_in x hx _ hsx (t - s) (by omega)).elim (fun m => h1 (e ▸ m)) fun m => h2 (e ▸ m)
  · simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hs hs'
    have := congrArg (off c) (mate_injOn x hx hs.2 hs'.2 (by
      rw [← add_off c (mate x _), ← add_off c (mate x (c + (s' : Fin n)))]
      exact congrArg (fun m : ℕ => c + (m : Fin n)) h))
    rwa [off_add (by omega), off_add (by omega)] at this
theorem cutOK : CutOK (cutL x c) := by
  have hlen : (cutL x c).length = n := by simp [cutL]
  have H : ∀ P S, cutL x c = P ++ S →
      P.length ≤ n ∧ hsum P = cnt x c P.length - cnt (fac x) c P.length := fun P S h => by
    have hl : P.length ≤ n := by rw [← hlen, h]; simp
    exact ⟨hl, by rw [← hsum_take x hx c _ hl, h]; simp⟩
  refine ⟨fun q hq => ?_, fun P S h => ?_, fun P S h => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
    simpa using fun h => Finset.disjoint_left.mp (disjoint_fac x hx) h
  · obtain ⟨hl, e⟩ := H P S h
    have := cnt_fac_le x hx c hcx hcf _ hl; omega
  · obtain ⟨hl, e⟩ := H P _ h
    have hl' : P.length < n := by rw [← hlen, h]; simp
    have hget : (cutL x c)[P.length]'(by omega) = (false, false) := by simp [h]
    simp only [cutL, List.getElem_ofFn, Prod.mk.injEq, decide_eq_false_iff_not] at hget
    have := cnt_fac_le x hx c hcx hcf _ hl
    have := cnt_le_fac x hx c hcx hcf _ hl (Or.inr hget); omega
  · obtain ⟨-, e⟩ := H (cutL x c) [] (by simp)
    rw [hlen] at e
    have := cnt_fac_le x hx c hcx hcf n le_rfl
    have := cnt_le_fac x hx c hcx hcf n le_rfl (Or.inl rfl); omega
theorem cut_exists : ∃ Ds : List (List Bool), Ds ≠ [] ∧ (∀ D ∈ Ds, IsDyck D) ∧
    (word x).rotate c.val = xU Ds ∧ (word (fac x)).rotate c.val = fU Ds := by
  have hhead : (cutL x c).head? = some (false, false) := by
    rw [List.head?_eq_getElem?, cutL, List.getElem?_ofFn]
    simp [Nat.pos_of_ne_zero (NeZero.ne n), hcx, hcf]
  obtain ⟨Ds, hne, hD, h1, h2⟩ := cut_form (cutL x c) hhead (cutOK x hx c hcx hcf)
  exact ⟨Ds, hne, hD, by rw [word_rotate c, ← h1, cutL, List.map_ofFn]; rfl,
    by rw [word_rotate c, ← h2, cutL, List.map_ofFn]; rfl⟩
end Counts
theorem exists_unmatched (x : Finset (Fin n)) (hx : 2 * x.card < n) : ∃ c, c ∉ x ∧ c ∉ fac x := by
  by_contra h
  push_neg at h
  have h1 := card_le_card (show univ ⊆ x ∪ fac x from fun c _ =>
    (em _).elim (mem_union_left _) (mem_union_right _ ∘ h c))
  have h2 := card_union_le x (fac x)
  rw [card_univ, Fintype.card_fin, card_fac x hx] at *
  omega
theorem Q_word_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (s : ℕ) :
    Q s (word (fac x)) = Q s (word x) := by
  obtain ⟨c, hcx, hcf⟩ := exists_unmatched x hx
  obtain ⟨Ds, hne, hD, h1, h2⟩ := cut_exists x hx c hcx hcf
  rw [Q_isRotated s (⟨c.val, rfl⟩ : word (fac x) ~r (word (fac x)).rotate c.val),
    Q_isRotated s (⟨c.val, rfl⟩ : word x ~r (word x).rotate c.val), h1, h2, Q_fU s Ds hne hD]
end MMN
