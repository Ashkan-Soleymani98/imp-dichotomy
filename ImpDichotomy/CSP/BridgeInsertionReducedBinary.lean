import ImpDichotomy.CSP.BridgeInsertionRepair
import ImpDichotomy.CSP.OptimalCoverPairs

/-!
# Reduced witnesses for a binary selected bridge insertion

One-consistency at the other endpoint produces a repair value in the
actual smaller domain.  Stable-cover invariance transfers the pair to
that repair.  The normalized bridge then accepts the pair twice, so all
three fresh variables remain in the copied smaller domain.

This proves the reduced deletion step when the selected table is binary;
it does not generalize the binary repair argument to higher arities.
-/

namespace ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
  (P : System X A m) (selected : Fin m) (i : (P.constraint selected).Index)
  [DecidableEq (P.constraint selected).Index]
  {w : ∀ x, (Fin k → A x) → A x}
  {c : OperationCongruence (w ((P.constraint selected).scope i))}
  [Finite (A ((P.constraint selected).scope i))]
  {B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
    (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))}

theorem binary_open_restricted_solution_of_least_cover
    (hinj : Function.Injective (P.constraint selected).scope)
    (hR : (P.constraint selected).Compatible w)
    (hsub : IsSubdirectRelation (P.constraint selected).relation)
    (hfork : coordinateFork (P.constraint selected).relation i = congruencePairs c)
    (hc : IsIrreducibleCongruence c) (hB : IsOptimalBridge c B)
    (j : (P.constraint selected).Index) (hij : i ≠ j)
    (hcover : ∀ q, q = i ∨ q = j)
    (D : ∀ x, Set (A x)) (hone : P.IsOneConsistentOn D)
    {S : Set (∀ q, A ((P.constraint selected).scope q))}
    (hleast : ∀ T, IsSubuniverse (Relations.productOperation (fun q => w ((P.constraint selected).scope q))) T →
      (P.constraint selected).relation ⊂ T → S ⊆ T)
    (a : ∀ x, A x) (haD : ∀ x, a x ∈ D x)
    (hother : ∀ q, q ≠ selected → (P.constraint q).Satisfies a)
    (ha : (fun q => a ((P.constraint selected).scope q)) ∈ S) :
    ∃ b ∈ D ((P.constraint selected).scope i),
      extend P selected i a b (a ((P.constraint selected).scope i)) b ∈
        (openSystem P selected i (coverAlignedBridge B (chosenStableCover hc))).restrictedSolutions
          (fun z => D (parent P selected i z)) := by
  have hcoord : (fun q => a ((P.constraint selected).scope q)) ∈
      coordinateExtension (P.constraint selected).relation i (chosenStableCover hc) := by
    apply hleast _ (coordinateExtension_closed _ hR i (chosenStableCover_compatible hc)) _ ha
    apply coordinateExtension_strict hsub
    rw [hfork]
    exact chosenStableCover_strict hc
  have hstable : StableBinary (coordinateFork (P.constraint selected).relation i) (chosenStableCover hc) := by
    rw [hfork]
    exact chosenStableCover_stable hc
  have hotherRow : ∃ b ∈ (P.constraint selected).relation,
      (∀ q, b q ∈ D ((P.constraint selected).scope q)) ∧ b j = a ((P.constraint selected).scope j) := by
    obtain ⟨b, hb, _, hbD, hbj⟩ := hone selected j (a ((P.constraint selected).scope j)) (haD _)
    exact ⟨b, hb, hbD, hbj⟩
  obtain ⟨b, hbD, hbR, hab⟩ := binary_reduced_coordinate_repair hij hcover
    (fun q => D ((P.constraint selected).scope q)) hstable
    (fun q => a ((P.constraint selected).scope q)) hcoord hotherRow
  refine ⟨b, hbD, ?_, ?_⟩
  · apply (open_solutions_iff P selected i _ hinj _).mpr
    exact ⟨hother, hbR, coverAlignedBridge_pair_of_cover hc hB.bridge hB.reflexive hab⟩
  · intro z
    cases z with
    | inl x => exact haD x
    | inr q =>
        fin_cases q
        · exact hbD
        · exact haD ((P.constraint selected).scope i)
        · exact hbD

end ImpDichotomy.CSP.Heterogeneous.BridgeInsertion
