import ImpDichotomy.CSP.MutualCrucialInductionHypotheses
import ImpDichotomy.CSP.NonlinkedNonlinearInduction

/-! # Actual linked connected descendants from the precise mutual IH

The nonlinked case is excluded by actual smaller-profile instances. The
smaller-final-profile 9.8 hypothesis supplies the typed critical tables.
If they are connected, the identity covering is the required descendant;
otherwise the explicit earlier-at-rank 9.6 hypothesis supplies an actual
normalized descendant. All argument decisions and scope injections are
retained as data for subsequent actual prime-replacement proofs.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X : Type} {A : X → Type} {m r : ℕ}

structure CrucialLinkedDescendant (P : System X A m) (w : ∀ x,(Fin r → A x) → A x)
    (D : ∀ x,Set (A x)) extends FiniteExpandedCover P w where
  index_decidableEq : ∀ j,DecidableEq (system.constraint j).Index
  scope_injective : ∀ j,Function.Injective (system.constraint j).scope
  crucial : letI := index_decidableEq
    system.IsCrucial (fun y => w (parent y)) (fun y => D (parent y))
  selection : letI := index_decidableEq
    LinkedConnectedSelection system (fun y => w (parent y))

attribute [instance] CrucialLinkedDescendant.index_decidableEq

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {w : (Fin r → D) → D}

theorem System.IsCrucial.exists_linked_connected_descendant_of_mutual_IH
    (B T : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    [∀ j,DecidableEq (P.constraint j).Index]
    {kind : ReductionKind} (hkind : kind≠.linear)
    (hmin : IsMinimalReductionOfType P.toScoped kind B T) (hproper : IsProperReduction P.toScoped B T)
    (hTne : ∀ x,(T.domains x).Nonempty) (hone : P.IsOneConsistentOn (fun x => B.relative T x))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hP : P.PreservedBy (fun x => B.operation x))
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (hcr : P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x))
    (bound : ℕ) (hbound : DomainProfile.domainRank P.toScoped.vars B.domains ≤ bound)
    (h97 : SmallerNonlinearIH w bound) (h98 : SmallerOneStepCriticalityIH w bound)
    (h96 : EarlierConnectedCoverIH w bound) :
    Nonempty (CrucialLinkedDescendant P (fun x => B.operation x) (fun x => B.relative T x)) := by
  classical
  have hlinked := hcr.isLinked_of_smaller_IH B T P hkind hmin.1 hTne hone hP hr hcycle hw hirr bound hbound h97
  have hfinal := (hmin.domainRank_lt hproper hw hr).trans_le hbound
  let F := h98 B T P hinj hP kind hmin hproper hfinal hTne hone hcycle hirr hcr
  by_cases hconnected : F.IsConnected
  · obtain ⟨j⟩ := hcr.nonempty
    have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
    let R : FiniteExpandedCover P (fun x => B.operation x) := {
      Variables := Fin n
      finite := inferInstance
      parent := id
      count := m
      system := P
      covering := ⟨fun j => Or.inl ⟨hinj j,j,Constraint.WeakerOrEquivalent.refl _⟩⟩
      compatible := hP
    }
    exact ⟨{
      toFiniteExpandedCover := R
      index_decidableEq := inferInstance
      scope_injective := hinj
      crucial := hcr
      selection := LinkedConnectedSelection.of_connected F hm hconnected hlinked
    }⟩
  · obtain ⟨C,hC,⟨L⟩⟩ := h96 B T P hinj hP kind hmin hproper hbound hTne hone hcycle hirr hcr F hconnected
    exact ⟨{
      toFiniteExpandedCover := C.toFinite
      index_decidableEq := normalizedExpandedCover_indexDecidableEq C
      scope_injective := C.normalized.scope_injective
      crucial := hC
      selection := L.toLinkedConnectedSelection
    }⟩

end ImpDichotomy.CSP.Heterogeneous
