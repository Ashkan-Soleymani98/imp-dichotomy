import ImpDichotomy.Algebra.HomogeneousReplacement

/-!
# Paired-extension relations

This is the relation D_n in Pinsker math/0211420, Lemmas 2.1.16--2.1.19,
written using coordinate maps and updates instead of ordered subsets.
The selected tuple contains a chosen entry and its paired witness in two
distinct positions. Repeated selections are allowed, since total
reflexivity handles them. Every definition is an actual relation.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D X Y : Type} {h : ℕ}

def cliqueExtension (R : Set (Fin h → D)) (X : Type) : Set (X → D) :=
  {b | ∀ e : Fin h → X, (fun i => b (e i)) ∈ R}

def pairedExtension (R : Set (Fin h → D)) (X : Type) : Set (X → D) :=
  {a | ∃ b ∈ cliqueExtension R X, ∀ e : Fin h → X, ∀ p q : Fin h, p ≠ q →
    Function.update (fun i => a (e i)) q (b (e p)) ∈ R}

theorem cliqueExtension_coordinate_map {R : Set (Fin h → D)}
    {b : X → D} (hb : b ∈ cliqueExtension R X) (e : Y → X) :
    (fun y => b (e y)) ∈ cliqueExtension R Y := fun f => hb (fun i => e (f i))

theorem pairedExtension_coordinate_map {R : Set (Fin h → D)}
    {a : X → D} (ha : a ∈ pairedExtension R X) (e : Y → X) :
    (fun y => a (e y)) ∈ pairedExtension R Y := by
  obtain ⟨b, hb, hpair⟩ := ha
  exact ⟨fun y => b (e y), cliqueExtension_coordinate_map hb e,
    fun f p q hpq => hpair (fun i => e (f i)) p q hpq⟩

theorem cliqueExtension_invariant (C : OperationClone D)
    {R : Set (Fin h → D)} (hR : C.Invariant R) (X : Type) :
    C.Invariant (cliqueExtension R X) := by
  intro n f hf a ha e
  exact hR n f hf (fun r i => a r (e i)) (fun r => ha r e)

theorem pairedExtension_invariant (C : OperationClone D)
    {R : Set (Fin h → D)} (hR : C.Invariant R) (X : Type) :
    C.Invariant (pairedExtension R X) := by
  classical
  intro n f hf a ha
  choose b hb hpair using ha
  refine ⟨powerOperation f b, cliqueExtension_invariant C hR X n f hf b hb, ?_⟩
  intro e p q hpq
  have hout := hR n f hf (fun r => Function.update (fun i => a r (e i)) q (b r (e p)))
    (fun r => hpair r e p q hpq)
  convert hout using 1
  funext i
  by_cases hiq : i = q
  · subst i
    simp only [Function.update_self, powerOperation]
  · simp only [Function.update_of_ne hiq, powerOperation]

theorem pairedExtension_symmetric (R : Set (Fin h → D)) (n : ℕ) :
    TotallySymmetric (pairedExtension R (Fin n)) :=
  fun _ ha e => pairedExtension_coordinate_map ha e

theorem subset_pairedExtension {R : Set (Fin h → D)}
    (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R) :
    R ⊆ pairedExtension R (Fin h) := by
  classical
  intro a ha
  refine ⟨a, fun e => hrefl.coordinate_map hsym ha e, ?_⟩
  intro e p q hpq
  apply hrefl
  intro hinj
  apply hpq
  apply hinj
  rw [Function.update_of_ne hpq, Function.update_self]

theorem pairedExtension_reflexive_of_previous_full
    {R : Set (Fin h → D)} {n : ℕ}
    (hfull : pairedExtension R (Fin n) = Set.univ) :
    TotallyReflexive (pairedExtension R (Fin (n + 1))) := by
  intro a ha
  obtain ⟨b, e, heq⟩ := noninjective_tuple_factor ha
  have hb : b ∈ pairedExtension R (Fin n) := hfull.symm ▸ Set.mem_univ _
  exact heq.symm ▸ pairedExtension_coordinate_map hb e

theorem IsMaximalReflexiveInvariant.pairedExtension_eq_or_full
    {C : OperationClone D} {R : Set (Fin h → D)}
    (hR : C.IsMaximalReflexiveInvariant R) :
    pairedExtension R (Fin h) = R ∨ pairedExtension R (Fin h) = Set.univ := by
  by_cases hfull : pairedExtension R (Fin h) = Set.univ
  · exact Or.inr hfull
  · apply Or.inl
    have hsubset := subset_pairedExtension hR.reflexive hR.symmetric
    exact hR.maximal _ (pairedExtension_invariant C hR.invariant _)
      (fun a ha => hsubset (hR.reflexive a ha))
      (pairedExtension_symmetric R _) hsubset hfull

theorem IsMaximalReflexiveInvariant.pairedExtension_full_of_ge
    {C : OperationClone D} {R : Set (Fin h → D)}
    (hR : C.IsMaximalReflexiveInvariant R)
    (hfull : pairedExtension R (Fin h) = Set.univ) :
    ∀ n, h ≤ n → pairedExtension R (Fin n) = Set.univ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hfull
  | succ n hn ih =>
    exact hR.maximal_arity (n + 1) (by omega) _ (pairedExtension_invariant C hR.invariant _)
      (pairedExtension_reflexive_of_previous_full ih) (pairedExtension_symmetric R _)

end ImpDichotomy.Algebra.OperationClone
