import MMNRulesCutInverse
import MMNRulesGoodCut

/-! Realizing balanced cyclic symbol strings as actual vertices. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

@[simp] theorem count_readBits (L : List Sym) : (readBits L).count true = ones L := by
  induction L with
  | nil => rfl
  | cons a L ih => cases a <;> simp [ih, Nat.add_comm]

@[simp] theorem count_word (x : Finset (Fin n)) : (MMN.word x).count true = x.card := by
  rw [← sym_word x]
  exact (count_readBits (sym x)).trans (ones_sym x)

theorem ht_count (L : List Bool) : ht L = 2 * (L.count true : ℤ) - L.length := by
  induction L with
  | nil => simp
  | cons b L ih => cases b <;> simp [ih] <;> omega

/-- A nonempty Dyck cut automatically has strictly more zeros than ones. -/
theorem sparse_of_cut (y : Finset (Fin n)) (r : ℕ) (Ds : List (List Bool))
    (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D)
    (h : (MMN.word y).rotate r = xU Ds) : 2 * y.card < n := by
  have hh := congrArg ht h
  rw [ht_count, MMN.ht_xU Ds hD] at hh
  have hc : ((MMN.word y).rotate r).count true = y.card := by
    exact (List.rotate_perm (MMN.word y) r).count_eq true |>.trans (count_word y)
  have hl : ((MMN.word y).rotate r).length = n := by simp [MMN.word]
  rw [hc, hl] at hh
  have hp : 0 < Ds.length := List.length_pos_iff.mpr hne
  omega

theorem sym_of_cut_nat (y : Finset (Fin n)) (r : ℕ)
    (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D)
    (h : (MMN.word y).rotate r = xU Ds) : (sym y).rotate r = symU Ds := by
  have hrw : (MMN.word y).rotate (r : Fin n).val = (MMN.word y).rotate r := by
    simpa only [Fin.val_natCast, MMN.word, List.length_ofFn] using List.rotate_mod (MMN.word y) r
  have hrs : (sym y).rotate (r : Fin n).val = (sym y).rotate r := by
    simpa only [Fin.val_natCast, sym_length] using List.rotate_mod (sym y) r
  rw [← hrs]
  exact sym_of_cut y (sparse_of_cut y r Ds hne hD h) (r : Fin n) Ds hne hD (hrw.trans h)

/-- Every binary list of the ambient length is a vertex word. -/
theorem exists_word (L : List Bool) (hl : L.length = n) : ∃ y : Finset (Fin n), MMN.word y = L := by
  classical
  let y : Finset (Fin n) := Finset.univ.filter fun j => L[j.val]'(by omega) = true
  refine ⟨y, ?_⟩
  apply List.ext_getElem (by simp [MMN.word, hl])
  intro j hj hj'
  simp only [MMN.word, List.getElem_ofFn, y, Finset.mem_filter, Finset.mem_univ, true_and]
  simp

/-- Realize a prescribed word at any rotation, not just at index zero. -/
theorem exists_word_rotate (L : List Bool) (hl : L.length = n) (r : ℕ) :
    ∃ y : Finset (Fin n), (MMN.word y).rotate r = L := by
  obtain ⟨y, hy⟩ := exists_word (L.rotate (n - r % n)) (by simpa using hl)
  refine ⟨y, ?_⟩
  rw [hy, ← List.rotate_mod _ r]
  simp only [List.length_rotate, hl]
  rw [List.rotate_rotate, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_neZero n)))]
  simpa only [← hl] using List.rotate_length L

/-- Recognition at a displayed free separator suffices to realize the whole cyclic string. -/
theorem exists_sym_rotate_cut (L : List Sym) (hl : L.length = n) (r c : ℕ)
    (t : List Sym) (he : L.rotate c = .free :: t) (ht : Good t) :
    ∃ y : Finset (Fin n), (sym y).rotate r = L := by
  obtain ⟨y, hy⟩ := exists_word_rotate (readBits L) (by simpa [readBits] using hl) r
  obtain ⟨D, Ds, hd, hds, htD⟩ := good_blocks t ht
  have hcut : (MMN.word y).rotate (r + c) = xU (D :: Ds) := by
    rw [← List.rotate_rotate, hy]
    change ((L.map fun a => decide (a = .one)).rotate c) = _
    rw [← List.map_rotate, he]
    change readBits (.free :: t) = _
    rw [readBits_cons, htD]
    simp [MMN.xU_cons]
  have hs := sym_of_cut_nat y (r + c) (D :: Ds) (by simp) (by simpa using And.intro hd hds) hcut
  refine ⟨y, List.rotate_injective c ?_⟩
  dsimp only
  rw [List.rotate_rotate, hs, he, htD, symU_cons]

/-- Any balanced symbol string containing a free separator is realizable. -/
theorem exists_sym_rotate_good (L : List Sym) (hl : L.length = n) (r : ℕ)
    (hg : Good L) (hf : Sym.free ∈ L) : ∃ y : Finset (Fin n), (sym y).rotate r = L := by
  obtain ⟨A, B, he⟩ := List.mem_iff_append.mp hf
  subst L
  have hA := hg.sep A B rfl
  obtain ⟨hga, hgb⟩ := good_split A (.free :: B) hg hA
  exact exists_sym_rotate_cut _ hl r A.length (B ++ A)
    (by rw [List.rotate_append_length_eq]; rfl)
    (good_append B A ((good_free_cons _).mp hgb) hga)

end MMN.Rules
