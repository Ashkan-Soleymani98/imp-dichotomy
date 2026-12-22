import ImpDichotomy.Algebra.InvariantSpectrum

/-!
# Minimal non-power-cardinality invariants

The full-projection argument of Pinsker math/0211420, Lemma 2.1.6,
following Quackenbush. Every coordinate has a genuine fork, since a
functional deletion would embed the relation in a smaller invariant of
power cardinality. A least non-full coordinate projection would instead
be strongly rich and forbid that fork. Hence all proper projections are
full. No relation-type classification is assumed.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {n m : ℕ}

omit [Fintype D] [Nontrivial D] in
theorem StronglyRich.eq_of_agree_off {R : Set (Fin n → D)}
    (hR : StronglyRich R) {a b : Fin n → D} (ha : a ∈ R) (hb : b ∈ R)
    (j : Fin n) (hab : ∀ i, i ≠ j → a i = b i) : a = b := by
  classical
  obtain ⟨c, hc, huniq⟩ := hR j a
  have haa : Function.update a j (a j) = a := Function.update_eq_self _ _
  have hab' : Function.update a j (b j) = b := by
    funext i
    by_cases hij : i = j
    · subst i
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne hij _ _).trans (hab i hij)
  have hmemA : Function.update a j (a j) ∈ R := by rw [haa]; exact ha
  have hmemB : Function.update a j (b j) ∈ R := by rw [hab']; exact hb
  have hj : a j = b j := (huniq (a j) hmemA).trans (huniq (b j) hmemB).symm
  funext i
  by_cases hij : i = j
  · exact hij.symm ▸ hj
  · exact hab i hij

omit [Nontrivial D] in
theorem nonpower_coordinate_fork
    (C : OperationClone D) {R : Set (Fin (m + 1) → D)} (hR : C.Invariant R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e)
    (hminimal : ∀ s < m + 1, ∀ S : Set (Fin s → D), C.Invariant S →
      ∃ e : ℕ, S.ncard = Fintype.card D ^ e) (j : Fin (m + 1)) :
    ∃ a ∈ R, ∃ b ∈ R, (∀ i, i ≠ j → a i = b i) ∧ a j ≠ b j := by
  classical
  let project : (Fin (m + 1) → D) → (Fin m → D) := fun a i => a (j.succAbove i)
  have hprojPower := hminimal m (Nat.lt_succ_self m) (project '' R)
    (hR.coordinate_image j.succAbove)
  have hnoninj : ¬ Set.InjOn project R := by
    intro hinj
    obtain ⟨e, he⟩ := hprojPower
    exact hnot ⟨e, (Set.ncard_image_of_injOn hinj).symm.trans he⟩
  unfold Set.InjOn at hnoninj
  push_neg at hnoninj
  obtain ⟨a, ha, b, hb, hproj, hne⟩ := hnoninj
  have hoff (i : Fin (m + 1)) (hij : i ≠ j) : a i = b i := by
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hij
    exact hq ▸ congrFun hproj q
  refine ⟨a, ha, b, hb, hoff, ?_⟩
  intro heq
  apply hne
  funext i
  by_cases hij : i = j
  · exact hij.symm ▸ heq
  · exact hoff i hij

/-- Every projection to fewer distinct coordinates of a minimal non-power
invariant is full, exactly the conclusion of Pinsker Lemma 2.1.6. -/
theorem nonpower_proper_projection_full
    (C : OperationClone D) (hc : C.ContainsConstants)
    {R : Set (Fin (m + 1) → D)} (hR : C.Invariant R)
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e)
    (hminimal : ∀ s < m + 1, ∀ S : Set (Fin s → D), C.Invariant S →
      ∃ e : ℕ, S.ncard = Fintype.card D ^ e) :
    ∀ n < m + 1, ∀ e : Fin n → Fin (m + 1), Function.Injective e →
      ((fun a : Fin (m + 1) → D => fun i => a (e i)) '' R) = Set.univ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn e he
    let S : Set (Fin n → D) := (fun a : Fin (m + 1) → D => fun i => a (e i)) '' R
    have hS : C.Invariant S := hR.coordinate_image e
    change S = Set.univ
    by_cases hfull : S = Set.univ
    · exact hfull
    by_contra hnotfull
    cases n with
    | zero =>
      let d : D := Classical.arbitrary D
      have hconst : (fun _ : Fin 0 => d) ∈ S := hS.constant_mem C hc d
      apply hfull
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro a ha
      have heq : (fun _ : Fin 0 => d) = a := funext (fun i => Fin.elim0 i)
      exact heq ▸ hconst
    | succ n =>
      have hdeletions (j : Fin (n + 1)) :
          ((fun a : Fin (n + 1) → D => fun i => a (j.succAbove i)) '' S) = Set.univ := by
        have hcomp := ih n (Nat.lt_succ_self n) (by omega)
          (fun i => e (j.succAbove i)) (he.comp (Fin.succAbove_right_injective (p := j)))
        simpa only [S, Set.image_image, Function.comp_def] using hcomp
      have hpower := hminimal (n + 1) hn S hS
      have hcard := card_eq_of_full_deletions_power hfull hdeletions hpower
      have hrich := stronglyRich_of_full_deletions_card hdeletions hcard
      let j : Fin (n + 1) := 0
      obtain ⟨a, ha, b, hb, hoff, hdiff⟩ := nonpower_coordinate_fork C hR hnot hminimal (e j)
      let a' : Fin (n + 1) → D := fun i => a (e i)
      let b' : Fin (n + 1) → D := fun i => b (e i)
      have ha' : a' ∈ S := ⟨a, ha, rfl⟩
      have hb' : b' ∈ S := ⟨b, hb, rfl⟩
      have heq : a' = b' := hrich.eq_of_agree_off ha' hb' j (by
        intro i hij
        exact hoff (e i) (fun heq => hij (he heq)))
      exact hdiff (congrFun heq j)

omit [Nontrivial D] in
theorem exists_least_nonpower_invariant (C : OperationClone D)
    (hbad : ∃ n : ℕ, ∃ R : Set (Fin n → D), C.Invariant R ∧
      ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) :
    ∃ n : ℕ, ∃ R : Set (Fin n → D), C.Invariant R ∧
      (¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) ∧
      ∀ s < n, ∀ S : Set (Fin s → D), C.Invariant S →
        ∃ e : ℕ, S.ncard = Fintype.card D ^ e := by
  classical
  let bad (n : ℕ) := ∃ R : Set (Fin n → D), C.Invariant R ∧
    ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e
  have hex : ∃ n, bad n := hbad
  obtain ⟨R, hR, hnot⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, R, hR, hnot, ?_⟩
  intro s hs S hS
  by_contra hnotS
  exact Nat.find_min hex hs ⟨S, hS, hnotS⟩

end ImpDichotomy.Algebra.OperationClone
