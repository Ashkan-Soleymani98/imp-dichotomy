import ImpDichotomy.CSP.BridgeInsertionSystems
import ImpDichotomy.CSP.BridgeCoordinateExtensions
import ImpDichotomy.CSP.CrucialInstances

/-!
# Actual solution recovery for the three-variable bridge gadget

The full gadget repairs to an original solution, including all current
domain restrictions on original variables.  Removing its diagonal pair
constraint is a strict compatible table weakening.  The reverse lifting
below is deliberately an ambient-carrier result: it does not assume that
the three fresh witnesses automatically belong to smaller domains.
-/

namespace ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
  (P : System X A m) (selected : Fin m) (i : (P.constraint selected).Index)
  [DecidableEq (P.constraint selected).Index]
  {w : ∀ x, (Fin k → A x) → A x}
  {c : OperationCongruence (w ((P.constraint selected).scope i))}
  {B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
    (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))}

theorem full_oldRead_solution (hinj : Function.Injective (P.constraint selected).scope)
    (hrect : RectangularAt (P.constraint selected).relation i)
    (hfork : coordinateFork (P.constraint selected).relation i = congruencePairs c)
    (hB : IsBridge c c B)
    (a : ∀ z : Variable X, A (parent P selected i z))
    (ha : a ∈ (fullSystem P selected i B (congruencePairs c)).Solutions) :
    oldRead P selected i a ∈ P.Solutions := by
  obtain ⟨hopen, hδ⟩ := (full_solutions_iff P selected i B (congruencePairs c) a).mp ha
  obtain ⟨hother, hsel, hbridge⟩ := (open_solutions_iff P selected i B hinj a).mp hopen
  have hrepair : (fun j => oldRead P selected i a ((P.constraint selected).scope j)) ∈
      (P.constraint selected).relation :=
    bridgeCoordinateExtension_repair (w := fun j => w ((P.constraint selected).scope j))
      i hrect hfork hB ⟨hsel, hbridge⟩ hδ
  intro j
  by_cases hj : j = selected
  · subst j
    exact hrepair
  · exact hother j hj

theorem full_restricted_unsatisfiable_of_original
    (hinj : Function.Injective (P.constraint selected).scope)
    (hrect : RectangularAt (P.constraint selected).relation i)
    (hfork : coordinateFork (P.constraint selected).relation i = congruencePairs c)
    (hB : IsBridge c c B) (D : ∀ x, Set (A x))
    (hunsat : P.restrictedSolutions D = ∅) :
    (fullSystem P selected i B (congruencePairs c)).restrictedSolutions
      (fun z => D (parent P selected i z)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hsol : oldRead P selected i a ∈ P.restrictedSolutions D :=
    ⟨full_oldRead_solution P selected i hinj hrect hfork hB a ha.1,
      fun x => ha.2 (.inl x)⟩
  rw [hunsat] at hsol
  exact hsol

theorem open_solution_lifting_least_cover
    (hinj : Function.Injective (P.constraint selected).scope)
    (hR : (P.constraint selected).Compatible w)
    (hsub : IsSubdirectRelation (P.constraint selected).relation)
    (hfork : coordinateFork (P.constraint selected).relation i = congruencePairs c)
    (hB : IsBridge c c B) {S : Set (∀ j, A ((P.constraint selected).scope j))}
    (hleast : ∀ T, IsSubuniverse (Relations.productOperation (fun j => w ((P.constraint selected).scope j))) T →
      (P.constraint selected).relation ⊂ T → S ⊆ T)
    (a : ∀ x, A x) (hother : ∀ j, j ≠ selected → (P.constraint j).Satisfies a)
    (ha : (fun j => a ((P.constraint selected).scope j)) ∈ S) :
    ∃ b u v : A ((P.constraint selected).scope i),
      extend P selected i a b u v ∈ (openSystem P selected i B).Solutions := by
  obtain ⟨⟨t, b, u, v⟩, ht, heq⟩ :=
    least_cover_subset_bridgeCoordinateExtension_projection i hR hsub hfork hB hleast ha
  change t = (fun j => a ((P.constraint selected).scope j)) at heq
  subst t
  refine ⟨b, u, v, (open_solutions_iff P selected i B hinj _).mpr ?_⟩
  exact ⟨hother, ht.1, ht.2⟩

end ImpDichotomy.CSP.Heterogeneous.BridgeInsertion
