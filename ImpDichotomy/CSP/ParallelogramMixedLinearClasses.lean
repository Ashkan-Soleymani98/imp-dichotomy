import ImpDichotomy.CSP.MixedReplacementAssignments
import ImpDichotomy.CSP.MinimalLinearClassReduction
import ImpDichotomy.CSP.MinimalLinearTableSupport
import ImpDichotomy.CSP.ScopedLinearClassProjections

/-! # Actual mixed linear classes retaining a replacement solution

Every mixed coordinate receives its actual kernel class. The old internal
classes are auxiliary boundary-completion inputs. The replacement classes
are minimal, nonempty and one-consistent and retain the original solution.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem exists_mixed_linear_classes_through_replacement
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (E : ClosedDomains (X := MixedVariable free) w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hne : ((mixedSystem U V free corners).toScoped.withDomains E.domains).NonemptyDomains)
    (hno : ∀ y∈(mixedSystem U V free corners).toScoped.vars,
      NoProperBinaryAbsorber (E.operation y) ∧ NoProperCenter (E.operation y))
    (hone : ((replacement U V free corners).toScoped.withDomains (E.replacementPart free).domains).IsOneConsistent)
    (htables : ∀ c∈(replacement U V free corners).toScoped.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hsat : ((replacement U V free corners).toScoped.withDomains
      (E.replacementPart free).domains).Solutions.Nonempty) :
    ∃ L : ClosedDomains (X := MixedVariable free) w,
      IsMinimalReductionOfType (mixedSystem U V free corners).toScoped .linear E L ∧
      ((replacement U V free corners).toScoped.withDomains (L.replacementPart free).domains).Solutions.Nonempty ∧
      ((replacement U V free corners).toScoped.withDomains (L.replacementPart free).domains).IsOneConsistent := by
  classical
  obtain ⟨φ,hφ⟩ := hsat
  let old : X → D := fun x => Classical.choose (hne (.inl x) (Finset.mem_univ _))
  let fresh : Variable free → D := fun z => φ ⟨z,Finset.mem_univ _⟩
  let α : (mixedSystem U V free corners).toScoped.vars → D :=
    fun y => assignmentLift free old fresh y.val
  have hα : ∀ y,α y∈E.domains y.val := by
    intro y
    exact assignmentLift_respects free E.domains old fresh
      (fun x => Classical.choose_spec (hne (.inl x) (Finset.mem_univ _)))
      (fun z => hφ.1 ⟨z,Finset.mem_univ _⟩) y.val
  apply exists_linear_class_projection (mixedSystem U V free corners).toScoped
    (replacement U V free corners).toScoped E α hα (replacementEmbedding free)
    (fun _ _ => Finset.mem_univ _) φ hφ ?_ hw hr hno hone htables
  intro z
  exact assignmentLift_embedding free old fresh z.val

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
