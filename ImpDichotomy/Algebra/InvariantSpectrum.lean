import ImpDichotomy.Algebra.MinimalInvariantRelations

/-!
# Cardinality and strongly rich invariant relations

A proper relation with full one-coordinate deletions has at least
|D|^(n-1) and fewer than |D|^n tuples. If its size is a power of |D|,
all deletion projections are bijections, hence the relation is strongly
rich. Applied to the checked minimal invariant, this gives an unconditional
split: a non-power-cardinality invariant, or a strongly rich invariant of
arity at least three. Neither almost-minimal spectrum nor the subsequent
strongly-rich/WNU group classification is assumed as a final theorem.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {n : ℕ}

def StronglyRich (R : Set (Fin n → D)) : Prop :=
  ∀ j : Fin n, ∀ a : Fin n → D, ∃! b : D, Function.update a j b ∈ R

theorem stronglyRich_of_full_deletions_card [Fintype D]
    {R : Set (Fin (n + 1) → D)}
    (hproj : ∀ j : Fin (n + 1),
      ((fun a : Fin (n + 1) → D => fun i => a (j.succAbove i)) '' R) = Set.univ)
    (hcard : R.ncard = Fintype.card D ^ n) : StronglyRich R := by
  classical
  letI : Fintype R := Fintype.ofFinite R
  intro j a
  let projection : R → (Fin n → D) := fun b i => b.val (j.succAbove i)
  have hsurj : Function.Surjective projection := by
    intro tail
    have htail : tail ∈ (fun a : Fin (n + 1) → D => fun i => a (j.succAbove i)) '' R :=
      (hproj j).symm ▸ Set.mem_univ tail
    obtain ⟨b, hb, hbtail⟩ := htail
    exact ⟨⟨b, hb⟩, hbtail⟩
  have heqcard : Fintype.card R = Fintype.card (Fin n → D) := by
    simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin] using hcard
  have hinj : Function.Injective projection :=
    ((Fintype.bijective_iff_surjective_and_card projection).mpr ⟨hsurj, heqcard⟩).1
  obtain ⟨b, hb⟩ := hsurj (fun i => a (j.succAbove i))
  have hupdate : Function.update a j (b.val j) = b.val := by
    funext x
    by_cases hxj : x = j
    · subst x
      exact Function.update_self _ _ _
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hxj
      rw [Function.update_of_ne hxj]
      exact hi ▸ (congrFun hb i).symm
  have hbmem : Function.update a j (b.val j) ∈ R := by
    rw [hupdate]
    exact b.property
  refine ⟨b.val j, hbmem, ?_⟩
  intro c hc
  have heqproj : projection (⟨Function.update a j c, hc⟩ : R) = projection b := by
    funext i
    change Function.update a j c (j.succAbove i) = b.val (j.succAbove i)
    rw [Function.update_of_ne (Fin.succAbove_ne j i)]
    exact (congrFun hb i).symm
  have heq := congrArg (fun b : R => b.val j) (hinj heqproj)
  simpa only [Function.update_self] using heq

theorem card_eq_of_full_deletions_power [Fintype D] [Nontrivial D]
    {R : Set (Fin (n + 1) → D)} (hproper : R ≠ Set.univ)
    (hproj : ∀ j : Fin (n + 1),
      ((fun a : Fin (n + 1) → D => fun i => a (j.succAbove i)) '' R) = Set.univ)
    (hpower : ∃ e : ℕ, R.ncard = Fintype.card D ^ e) :
    R.ncard = Fintype.card D ^ n := by
  classical
  letI : Fintype R := Fintype.ofFinite R
  let j : Fin (n + 1) := 0
  have hsurj : Function.Surjective (fun b : R => fun i => b.val (j.succAbove i)) := by
    intro tail
    have htail : tail ∈ (fun a : Fin (n + 1) → D => fun i => a (j.succAbove i)) '' R :=
      (hproj j).symm ▸ Set.mem_univ tail
    obtain ⟨b, hb, hbtail⟩ := htail
    exact ⟨⟨b, hb⟩, hbtail⟩
  have hlower : Fintype.card D ^ n ≤ R.ncard := by
    simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_surjective _ hsurj
  have hupper : R.ncard < Fintype.card D ^ (n + 1) := by
    have hlt := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hproper)
    simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using hlt
  obtain ⟨e, he⟩ := hpower
  have hbase : 1 < Fintype.card D := Fintype.one_lt_card
  have hne : n ≤ e := (Nat.pow_le_pow_iff_right hbase).mp (he ▸ hlower)
  have hen : e < n + 1 := (Nat.pow_lt_pow_iff_right hbase).mp (he ▸ hupper)
  have heq : e = n := by omega
  exact heq ▸ he

theorem StronglyRich.binary_eq_equality
    {R : Set (Fin 2 → D)} (hrich : StronglyRich R)
    (hconstant : ∀ d : D, (fun _ : Fin 2 => d) ∈ R) :
    R = {a | a 0 = a 1} := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, hunique⟩ := hrich 0 (fun _ => a 1)
    have ha₀ : Function.update (fun _ : Fin 2 => a 1) 0 (a 0) = a := by
      funext i
      fin_cases i <;> simp
    have ha₁ : Function.update (fun _ : Fin 2 => a 1) 0 (a 1) = (fun _ : Fin 2 => a 1) :=
      Function.update_eq_self _ _
    have hmem₀ : Function.update (fun _ : Fin 2 => a 1) 0 (a 0) ∈ R := by
      rw [ha₀]
      exact ha
    have hmem₁ : Function.update (fun _ : Fin 2 => a 1) 0 (a 1) ∈ R := by
      rw [ha₁]
      exact hconstant (a 1)
    exact (hunique (a 0) hmem₀).trans (hunique (a 1) hmem₁).symm
  · intro ha
    have heq : (fun _ : Fin 2 => a 1) = a := by
      funext i
      fin_cases i
      · exact ha.symm
      · rfl
    exact heq ▸ hconstant (a 1)

/-- Actual unconditional starting split for the classification proof. The
non-power branch is the input to the Quackenbush homogeneous-relation
argument; the rich branch is the input to the WNU group argument. -/
theorem exists_nonpower_or_stronglyRich_invariant [Fintype D] [Nontrivial D]
    (C : OperationClone D) (hc : C.ContainsConstants) (hproper : C ≠ ⊤) :
    (∃ n : ℕ, ∃ R : Set (Fin n → D), C.Invariant R ∧
      ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) ∨
    (∃ n : ℕ, ∃ R : Set (Fin n → D), 3 ≤ n ∧ C.Invariant R ∧ StronglyRich R) := by
  classical
  by_cases hbad : ∃ n : ℕ, ∃ R : Set (Fin n → D), C.Invariant R ∧
      ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e
  · exact Or.inl hbad
  right
  obtain ⟨n, R, hn, hR, hnot, hminimal⟩ := C.exists_minimal_nondiagonal_invariant hc hproper
  have hpower : ∃ e : ℕ, R.ncard = Fintype.card D ^ e := by
    by_contra hnone
    exact hbad ⟨n, R, hR, hnone⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hproperR : R ≠ Set.univ := fun heq => hnot (heq.symm ▸ isDiagonal_univ)
  have hproj (j : Fin (m + 1)) :
      ((fun a : Fin (m + 1) → D => fun i => a (j.succAbove i)) '' R) = Set.univ :=
    coordinate_image_eq_univ_of_minimal_nondiagonal C (by omega) hR hnot hminimal
      (Nat.lt_succ_self m) j.succAbove (Fin.succAbove_right_injective (p := j))
  have hcard := card_eq_of_full_deletions_power hproperR hproj hpower
  have hrich := stronglyRich_of_full_deletions_card hproj hcard
  have hthree : 3 ≤ m + 1 := by
    by_contra hsmall
    have hm : m = 1 := by omega
    subst m
    have heq := hrich.binary_eq_equality (hR.constant_mem C hc)
    exact hnot (heq.symm ▸ isDiagonal_single_equality (0 : Fin 2) 1)
  exact ⟨m + 1, R, hthree, hR, hrich⟩

end ImpDichotomy.Algebra.OperationClone
