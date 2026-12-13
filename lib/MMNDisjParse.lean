import MMNDisjBasic

/-! Canonical parsing at a marked mountain and at its following free separator. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem zero_run_unique (a b : ℕ) (X Y : List Sym)
    (h : Z a ++ .free :: X = Z b ++ .free :: Y) : a = b ∧ X = Y := by
  induction a generalizing b with
  | zero => cases b <;> simp_all [Z, List.replicate_succ]
  | succ a ih =>
    cases b with
    | zero => simp [Z, List.replicate_succ] at h
    | succ b =>
      have hh : Z a ++ .free :: X = Z b ++ .free :: Y := by
        simpa [Z, List.replicate_succ] using h
      obtain ⟨hab, hxy⟩ := ih b hh
      exact ⟨by omega, hxy⟩

theorem rotate_marked_hill (x : Finset (Fin n)) (p : Fin n) (r a j : ℕ)
    (U B : List Sym) (hj : j < a)
    (hs : (sym x).rotate r = U ++ dk (bb a) ++ .free :: B)
    (hp : ((r + U.length + j : ℕ) : Fin n) = p) :
    (sym x).rotate p.val = O (a-j) ++ Z a ++ .free :: (B ++ U ++ O j) := by
  have ho : O a = O j ++ O (a-j) := by
    simp only [O, ← List.replicate_add]; congr 1; omega
  have hs' : (sym x).rotate r = (U ++ O j) ++
      (O (a-j) ++ Z a ++ .free :: B) := by
    simpa only [dk_bb, ho, List.append_assoc] using hs
  have hh := rotate_after_prefix x r (U ++ O j) _ hs'
  have hi : (r + (U ++ O j).length) % n = p.val := by
    have := congrArg Fin.val hp
    simpa only [Fin.val_natCast, List.length_append, O, List.length_replicate, Nat.add_assoc] using this
  rw [hi] at hh
  simpa [List.append_assoc] using hh

/-- Two mountains containing the same marked one have the same size and offset. -/
theorem marked_hill_unique (x : Finset (Fin n)) (p : Fin n)
    (r r' a a' j j' : ℕ) (U U' B B' : List Sym)
    (hj : j < a) (hj' : j' < a')
    (hs : (sym x).rotate r = U ++ dk (bb a) ++ .free :: B)
    (hs' : (sym x).rotate r' = U' ++ dk (bb a') ++ .free :: B')
    (hp : ((r + U.length + j : ℕ) : Fin n) = p)
    (hp' : ((r' + U'.length + j' : ℕ) : Fin n) = p) :
    a = a' ∧ j = j' ∧ B ++ U = B' ++ U' := by
  have hh := (rotate_marked_hill x p r a j U B hj hs hp).symm.trans
    (rotate_marked_hill x p r' a' j' U' B' hj' hs' hp')
  have hz : Z a = .zero :: Z (a-1) := by
    conv_lhs => rw [show a = (a-1)+1 by omega]
    simp [Z, List.replicate_succ]
  have hz' : Z a' = .zero :: Z (a'-1) := by
    conv_lhs => rw [show a' = (a'-1)+1 by omega]
    simp [Z, List.replicate_succ]
  rw [hz, hz'] at hh
  obtain ⟨hd, ht⟩ := one_run_unique (a-j) (a'-j') _ _
    (by simpa [List.append_assoc] using hh)
  obtain ⟨ha, hb⟩ := zero_run_unique (a-1) (a'-1) _ _
    (by simpa [List.append_assoc] using ht)
  have haa : a = a' := by omega
  have hjj : j = j' := by omega
  subst a'; subst j'
  exact ⟨rfl, rfl, List.append_cancel_right (by simpa only [List.append_assoc] using hb)⟩

/-- A compact display of the marked mountain, allowing an arbitrary left prefix. -/
def Hill (x : Finset (Fin n)) (p : Fin n) (u : List Bool) (a : ℕ) (B : List Sym) : Prop :=
  ∃ r j, j < a ∧ (sym x).rotate r = dk u ++ dk (bb a) ++ .free :: B ∧
    ((r + u.length + j : ℕ) : Fin n) = p

theorem Hill.unique {x : Finset (Fin n)} {p : Fin n} {u u' : List Bool}
    {a a' : ℕ} {B B' : List Sym} (h : Hill x p u a B) (h' : Hill x p u' a' B') :
    a = a' ∧ B ++ dk u = B' ++ dk u' := by
  obtain ⟨r,j,hj,hs,hp⟩ := h
  obtain ⟨r',j',hj',hs',hp'⟩ := h'
  obtain ⟨ha,_,ht⟩ := marked_hill_unique x p r r' a a' j j' (dk u) (dk u') B B'
    hj hj' hs hs' (by simpa [dk_length] using hp) (by simpa [dk_length] using hp')
  exact ⟨ha,ht⟩

theorem hill_of_hits (x : Finset (Fin n)) (p : Fin n) (r a : ℕ)
    (u : List Bool) (B : List Sym)
    (hs : (sym x).rotate r = dk u ++ dk (bb a) ++ .free :: B)
    (hp : hits p r u.length (u.length+a)) : Hill x p u a B := by
  obtain ⟨j,hj0,hj,hp⟩ := hp
  exact ⟨r,j-u.length,by omega,hs,by convert hp using 2 <;> omega⟩

end MMN.Disj
