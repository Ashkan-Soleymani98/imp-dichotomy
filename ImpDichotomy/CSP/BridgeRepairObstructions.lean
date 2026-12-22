import ImpDichotomy.CSP.CoordinateFibers
import ImpDichotomy.CSP.CrucialBinaryBridgeSolution

/-!
# A concrete higher-arity obstruction when reduced bridge lifting fails

The simultaneous weakening assignment lies in the ambient deletion hull.
Its coordinate-repair fiber is a nonempty closed congruence class.  If
the reduced open gadget has no solution, this entire actual class is
disjoint from the selected smaller domain: every reduced repair would
explicitly construct all three required fresh values.

This is a derived obstruction, not a supplied fiber-extension principle.
Eliminating it for the source's minimal reductions remains a later step.
-/

namespace ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]

structure ReducedRepairObstruction (P : System X A m) (selected : Fin m)
    [DecidableEq (P.constraint selected).Index] (i : (P.constraint selected).Index)
    (w : ∀ x, (Fin k → A x) → A x)
    (c : OperationCongruence (w ((P.constraint selected).scope i)))
    (D : ∀ x, Set (A x)) (δ : Set (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i))) where
  assignment : ∀ x, A x
  domains : ∀ x, assignment x ∈ D x
  others : ∀ q, q ≠ selected → (P.constraint q).Satisfies assignment
  missing : (fun q => assignment ((P.constraint selected).scope q)) ∉ (P.constraint selected).relation
  inDeletionHull : (fun q => assignment ((P.constraint selected).scope q)) ∈ deletionHull (P.constraint selected).relation
  ambient : A ((P.constraint selected).scope i)
  ambient_mem : ambient ∈ coordinateFiber (P.constraint selected).relation
    (fun q => assignment ((P.constraint selected).scope q)) i
  ambient_pair : (assignment ((P.constraint selected).scope i), ambient) ∈ δ
  fiber_closed : IsSubuniverse (w ((P.constraint selected).scope i))
    (coordinateFiber (P.constraint selected).relation (fun q => assignment ((P.constraint selected).scope q)) i)
  fiber_class : coordinateFiber (P.constraint selected).relation
    (fun q => assignment ((P.constraint selected).scope q)) i = {b | c.setoid.r ambient b}
  disjoint : Disjoint
    (coordinateFiber (P.constraint selected).relation (fun q => assignment ((P.constraint selected).scope q)) i)
    (D ((P.constraint selected).scope i))

variable (P : System X A m) [∀ q, DecidableEq (P.constraint q).Index]
  (selected : Fin m) (i : (P.constraint selected).Index)
  {w : ∀ x, (Fin k → A x) → A x}
  {c : OperationCongruence (w ((P.constraint selected).scope i))}
  [Finite (A ((P.constraint selected).scope i))]
  {B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
    (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))}

theorem open_restricted_solution_of_repair
    (hinj : Function.Injective (P.constraint selected).scope)
    (hc : IsIrreducibleCongruence c) (hB : IsOptimalBridge c B)
    (D : ∀ x, Set (A x)) (a : ∀ x, A x) (haD : ∀ x, a x ∈ D x)
    (hother : ∀ q, q ≠ selected → (P.constraint q).Satisfies a)
    (b : A ((P.constraint selected).scope i)) (hbD : b ∈ D ((P.constraint selected).scope i))
    (hbR : b ∈ coordinateFiber (P.constraint selected).relation (fun q => a ((P.constraint selected).scope q)) i)
    (hpair : (a ((P.constraint selected).scope i), b) ∈ chosenStableCover hc) :
    extend P selected i a b (a ((P.constraint selected).scope i)) b ∈
      (openSystem P selected i (coverAlignedBridge B (chosenStableCover hc))).restrictedSolutions
        (fun z => D (parent P selected i z)) := by
  constructor
  · apply (open_solutions_iff P selected i _ hinj _).mpr
    exact ⟨hother, hbR, coverAlignedBridge_pair_of_cover hc hB.bridge hB.reflexive hpair⟩
  · intro z
    cases z with
    | inl x => exact haD x
    | inr q =>
        fin_cases q
        · exact hbD
        · exact haD ((P.constraint selected).scope i)
        · exact hbD

theorem crucial_repair_obstruction_of_open_empty
    [Finite (∀ q, A ((P.constraint selected).scope q))]
    (hinj : Function.Injective (P.constraint selected).scope)
    (hR : IsMeetIrreducible (Relations.productOperation (fun q => w ((P.constraint selected).scope q)))
      (P.constraint selected).relation)
    (hsub : IsSubdirectRelation (P.constraint selected).relation)
    (hrect : RectangularAt (P.constraint selected).relation i)
    (hfork : coordinateFork (P.constraint selected).relation i = congruencePairs c)
    (hw : IsIdempotent (w ((P.constraint selected).scope i)))
    (hc : IsIrreducibleCongruence c) (hB : IsOptimalBridge c B)
    (D : ∀ x, Set (A x)) (hcr : P.IsCrucialConstraint w D selected)
    (hempty : (openSystem P selected i (coverAlignedBridge B (chosenStableCover hc))).restrictedSolutions
      (fun z => D (parent P selected i z)) = ∅) :
    Nonempty (ReducedRepairObstruction P selected i w c D (chosenStableCover hc)) := by
  obtain ⟨S, hS, hstrict, hleast⟩ := hR.exists_cover
  obtain ⟨a, ha, haD⟩ := hcr.weakened_solution
  letI (x : X) : Nonempty (A x) := ⟨a x⟩
  have haS : (fun q => a ((P.constraint selected).scope q)) ∈ S :=
    ha.2 ((P.constraint selected).withRelation S) hS
      ((P.constraint selected).withRelation_weakerThan_of_strict hinj hstrict)
  have hcrit : IsCritical (fun q => w ((P.constraint selected).scope q)) (P.constraint selected).relation :=
    ⟨hR, hcr.no_dummy⟩
  have hhull := hcrit.cover_subset_deletionHull hleast haS
  have hcoord : (fun q => a ((P.constraint selected).scope q)) ∈
      coordinateExtension (P.constraint selected).relation i (chosenStableCover hc) := by
    apply hleast _ (coordinateExtension_closed _ hR.closed i (chosenStableCover_compatible hc)) _ haS
    apply coordinateExtension_strict hsub
    rw [hfork]
    exact chosenStableCover_strict hc
  obtain ⟨base, hbase, hpair⟩ := hcoord
  have hmissing : (fun q => a ((P.constraint selected).scope q)) ∉ (P.constraint selected).relation := by
    intro hmem
    have hsol : a ∈ P.restrictedSolutions D := by
      refine ⟨?_, haD⟩
      intro q
      by_cases hq : q = selected
      · subst q
        exact hmem
      · exact ha.1 q hq
    rw [hcr.unsatisfiable] at hsol
    exact hsol
  refine ⟨{
    assignment := a
    domains := haD
    others := ha.1
    missing := hmissing
    inDeletionHull := hhull
    ambient := base
    ambient_mem := hbase
    ambient_pair := hpair
    fiber_closed := coordinateFiber_closed (w := fun q => w ((P.constraint selected).scope q))
      (c := c) _ i hrect hfork hw hbase
    fiber_class := coordinateFiber_eq_class (w := fun q => w ((P.constraint selected).scope q))
      (c := c) _ i hrect hfork hbase
    disjoint := ?_ }⟩
  apply Set.disjoint_left.mpr
  intro b hbR hbD
  have hstable : StableBinary (coordinateFork (P.constraint selected).relation i) (chosenStableCover hc) := by
    rw [hfork]
    exact chosenStableCover_stable hc
  have hab := coordinateFiber_cover_pair _ i hstable hbase hpair hbR
  have hsol := open_restricted_solution_of_repair P selected i hinj hc hB D a haD ha.1 b hbD hbR hab
  rw [hempty] at hsol
  exact hsol

end ImpDichotomy.CSP.Heterogeneous.BridgeInsertion
