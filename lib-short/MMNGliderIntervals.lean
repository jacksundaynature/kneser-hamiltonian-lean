import MMNGliderLists
namespace MMN.Glider
open KneserW
theorem head_le_last {xs : List ℕ} {a b : ℕ} (hs : (a::xs).Pairwise (· ≤ ·))
    (he : (a::xs).getLast? = some b) : a ≤ b := by
  rcases List.mem_cons.1 (List.mem_of_getLast? he) with rfl | h
  exacts [le_rfl, List.rel_of_pairwise_cons hs h]
theorem telescope {β : Type*} (f : ℕ → ℕ → List β)
    (hf : ∀ a c b, a ≤ c → c ≤ b → f a c ++ f c b = f a b) (hb : ∀ b, f b b = [])
    (xs : List ℕ) (a b : ℕ) (hs : (a::xs).Pairwise (· ≤ ·)) (he : (a::xs).getLast? = some b) :
    ((a::xs).zip xs).flatMap (fun ab => f ab.1 ab.2) = f a b := by
  induction xs generalizing a with
  | nil => simp at he; simp [he, hb]
  | cons c xs ih =>
    have he' : (c::xs).getLast? = some b := by simpa using he
    simp [ih c hs.of_cons he', hf a c b (List.rel_of_pairwise_cons hs (by simp))
      (head_le_last hs.of_cons he')]
theorem hills_telescope {β : Type*} (D : List Bool) (hD : ht D = 0) (f : ℕ → ℕ → List β)
    (hf : ∀ a c b, a ≤ c → c ≤ b → f a c ++ f c b = f a b) (hb : ∀ b, f b b = [])
    (g : ℕ × List Bool → List β) (hg : ∀ a b, b ≤ D.length → g (a, seg D a b) = f a b) :
    (hills D).flatMap g = f 0 D.length := by
  have hh : ((List.range (D.length+1)).filter fun t => decide (hAt D t = 0)).head? = some 0 := by
    rw [List.range_eq_range', List.range'_succ]; simp
  obtain ⟨xs, hxs⟩ := List.head?_eq_some_iff.1 hh
  have hl : ((List.range (D.length+1)).filter fun t => decide (hAt D t = 0)).getLast? =
      some D.length := by
    rw [List.range_succ, List.filter_append]; simp [hD]
  simp only [hills, List.flatMap_map, hxs, List.tail_cons]
  rw [← telescope f hf hb xs 0 D.length (by rw [← hxs]; exact List.pairwise_le_range.filter _)
    (by rw [← hxs]; exact hl)]
  refine List.flatMap_congr fun ab hab => hg _ _ ?_
  have h := List.mem_cons_of_mem 0 (List.of_mem_zip hab).2
  rw [← hxs] at h; simp at h; omega
theorem markers_and_gaps (xs : List ℕ) (a b : ℕ)
    (hs : (a::xs).Pairwise (· < ·)) (he : (a::xs).getLast? = some b) :
    ((a::xs) ++ (((a::xs).zip xs).flatMap fun ab =>
      List.range' (ab.1+1) (ab.2-(ab.1+1)))).Perm (List.range' a (b+1-a)) := by
  induction xs generalizing a with
  | nil => simp at he; simp [he]
  | cons c xs ih =>
    have he' : (c::xs).getLast? = some b := by simpa using he
    have h1 := List.rel_of_pairwise_cons hs (by simp : c ∈ c::xs)
    have h2 := head_le_last (hs.of_cons.imp le_of_lt) he'
    have e : a :: (List.range' (a+1) (c-(a+1)) ++ List.range' c (b+1-c)) =
        List.range' a (b+1-a) := by
      rw [show b+1-a = (c-(a+1) + (b+1-c)) + 1 by omega, List.range'_succ,
        ← List.range'_append_1, show a+1+(c-(a+1)) = c by omega]
    rw [← e]
    simpa using ((List.perm_append_comm_assoc _ _ _).trans
      ((ih c hs.of_cons he').append_left _)).cons a
end MMN.Glider
