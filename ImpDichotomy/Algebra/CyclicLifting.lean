import ImpDichotomy.Algebra.Homomorphisms
import ImpDichotomy.Algebra.CyclicCriterion

/-!
# Lifting cyclicity through subuniverses and homomorphisms

The structural reductions in Barto--Kozik Claims 4.5 and 4.6 and Lemma 4.19.
A cyclic term on a quotient puts all coordinates into one fiber; the
constant-tuple property inside that fiber then supplies a constant tuple.
-/

namespace ImpDichotomy.CyclicLifting

open Algebra CyclicCriterion

variable {D E : Type} {k p : ℕ}

def coordinateProjection (R : Set (ZMod p → D)) (i : ZMod p) : Set D :=
  {a | ∃ v ∈ R, v i = a}

theorem coordinateProjection_isSubuniverse
    {t : (Fin k → D) → D} {R : Set (ZMod p → D)}
    (hclosed : ClosedUnder t R) (i : ZMod p) :
    IsSubuniverse t (coordinateProjection R i) := by
  classical
  intro a ha
  choose v hv hvi using ha
  refine ⟨fun l => t (fun j => v j l), hclosed v hv, ?_⟩
  exact congrArg t (funext hvi)

theorem coordinateProjection_eq
    {R : Set (ZMod p → D)} (hshift : TranslationInvariant R) (i j : ZMod p) :
    coordinateProjection R i = coordinateProjection R j := by
  apply Set.Subset.antisymm
  · rintro a ⟨v, hv, hvi⟩
    refine ⟨rotate (i - j) v, hshift v hv _, ?_⟩
    change v (j + (i - j)) = a
    rw [show j + (i - j) = i by abel]
    exact hvi
  · rintro a ⟨v, hv, hvj⟩
    refine ⟨rotate (j - i) v, hshift v hv _, ?_⟩
    change v (i + (j - i)) = a
    rw [show i + (j - i) = j by abel]
    exact hvj

/-- A cyclic relation meeting a power of a subuniverse inherits a constant
tuple from the induced algebra on that subuniverse. -/
theorem constant_of_nonempty_subuniverse_restriction
    {t : (Fin k → D) → D} {B : Set D} (hB : IsSubuniverse t B)
    (hconstant : ConstantTupleProperty (p := p) (restrictedOperation hB))
    (R : Set (ZMod p → D)) (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hne : ∃ a ∈ R, ∀ i, a i ∈ B) : ∃ b : D, (fun _ : ZMod p => b) ∈ R := by
  let S : Set (ZMod p → B) := {a | (fun i => (a i).val) ∈ R}
  have hSne : S.Nonempty := by
    obtain ⟨a, ha, haB⟩ := hne
    exact ⟨fun i => ⟨a i, haB i⟩, ha⟩
  have hSshift : TranslationInvariant S := by
    intro a ha s
    exact hshift (fun i => (a i).val) ha s
  have hSclosed : ClosedUnder (restrictedOperation hB) S := by
    intro a ha
    exact hclosed (fun j i => (a j i).val) ha
  obtain ⟨b, hb⟩ := hconstant S hSne hSshift hSclosed
  exact ⟨b.val, hb⟩

/-- Claim 4.6's subuniverse reduction: if all proper nonempty subuniverses
already have the constant-tuple property, a cyclic counterexample must be
subdirect in every coordinate. -/
theorem constant_or_all_coordinateProjections_full
    {t : (Fin k → D) → D}
    (hproper : ∀ (B : Set D) (hB : IsSubuniverse t B), B.Nonempty →
      B ≠ Set.univ → ConstantTupleProperty (p := p) (restrictedOperation hB))
    (R : Set (ZMod p → D)) (hne : R.Nonempty)
    (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R) :
    (∃ b : D, (fun _ : ZMod p => b) ∈ R) ∨
      ∀ i : ZMod p, coordinateProjection R i = Set.univ := by
  classical
  let B : Set D := coordinateProjection R 0
  have hBclosed : IsSubuniverse t B := coordinateProjection_isSubuniverse hclosed 0
  obtain ⟨a, ha⟩ := hne
  have hBne : B.Nonempty := ⟨a 0, a, ha, rfl⟩
  by_cases hBfull : B = Set.univ
  · right
    intro i
    exact (coordinateProjection_eq hshift i 0).trans hBfull
  · left
    apply constant_of_nonempty_subuniverse_restriction hBclosed
      (hproper B hBclosed hBne hBfull) R hshift hclosed
    refine ⟨a, ha, ?_⟩
    intro i
    have hi : a i ∈ coordinateProjection R i := ⟨a, ha, rfl⟩
    change a i ∈ coordinateProjection R 0
    rwa [← coordinateProjection_eq hshift i 0]

/-- Any syntactic cyclic term descends along a surjective homomorphism. -/
theorem cyclic_term_of_surjective_hom
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) (hsurj : Function.Surjective h)
    (term : AlgebraTerm k (ZMod p))
    (hcyclic : ∀ (s : ZMod p) (a : ZMod p → D),
      term.eval tD (rotate s a) = term.eval tD a) :
    ∀ (s : ZMod p) (a : ZMod p → E), term.eval tE (rotate s a) = term.eval tE a := by
  classical
  intro s a
  choose b hb using fun i => hsurj (a i)
  have heq := congrArg h (hcyclic s b)
  simpa only [h.map_term, rotate, hb] using heq

/-- The core of Claim 4.5 / Lemma 4.19. A quotient cyclic term and constant
tuple properties in all its fibers imply the constant-tuple property upstairs. -/
theorem constantTupleProperty_of_cyclic_hom_and_fibers
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) (htE : IsIdempotent tE)
    (term : AlgebraTerm k (ZMod p))
    (hcyclic : ∀ (s : ZMod p) (a : ZMod p → E),
      term.eval tE (rotate s a) = term.eval tE a)
    (hfibers : ∀ b : E, ConstantTupleProperty (p := p)
      (restrictedOperation (h.fiber_isSubuniverse htE b))) :
    ConstantTupleProperty (p := p) tD := by
  intro R hne hshift hclosed
  obtain ⟨a, ha⟩ := hne
  let b : ZMod p → D := fun i => term.eval tD (rotate i a)
  have hbR : b ∈ R := by
    have hmem := term_tuple_mem tD term R hclosed
      (fun s => rotate s a) (fun s => hshift a ha s)
    have heq : (fun i => term.eval tD (fun s => rotate s a i)) = b := by
      funext i
      apply congrArg (fun args => term.eval tD args)
      funext s
      exact congrArg a (add_comm i s)
    exact heq ▸ hmem
  let c : E := term.eval tE (fun i => h (a i))
  have hbfiber (i : ZMod p) : b i ∈ h.fiber c := by
    change h (term.eval tD (rotate i a)) = c
    rw [h.map_term]
    exact hcyclic i (fun j => h (a j))
  exact constant_of_nonempty_subuniverse_restriction
    (h.fiber_isSubuniverse htE c) (hfibers c) R hshift hclosed ⟨b, hbR, hbfiber⟩

/-- The quotient form of the structural lifting lemma, stated using only
constant-tuple properties. Finiteness is used to recover the quotient term
through the already proved Lemma 4.4. -/
theorem constantTupleProperty_of_hom_and_fibers [NeZero p] [Fintype E]
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) (htE : IsIdempotent tE)
    (hquotient : ConstantTupleProperty (p := p) tE)
    (hfibers : ∀ b : E, ConstantTupleProperty (p := p)
      (restrictedOperation (h.fiber_isSubuniverse htE b))) :
    ConstantTupleProperty (p := p) tD := by
  obtain ⟨term, hcyclic⟩ := exists_cyclic_term_of_constantTupleProperty tE hquotient
  exact constantTupleProperty_of_cyclic_hom_and_fibers h htE term hcyclic hfibers

end ImpDichotomy.CyclicLifting
