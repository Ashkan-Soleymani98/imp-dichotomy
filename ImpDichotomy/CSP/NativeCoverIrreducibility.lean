import ImpDichotomy.CSP.NativeCanonicalCoverIrreducibility
import ImpDichotomy.CSP.NativeCoverCanonicalSource
import ImpDichotomy.CSP.NativeCoverRenaming
import ImpDichotomy.CSP.InitialStrategies
import ImpDichotomy.CSP.NativeScopedPaths

/-!
# Actual cycle consistency and irreducibility of arbitrary native covers

Original injective scopes give the actual canonical-to-native covering.
Composing it with the supplied native covering permits the literal
parent-projection irreducibility proof, without target normalization or
a supplied canonical-system identity. Native path-cycle consistency works
on every finite variable type. Actual finite renaming supplies the existing
scoped cycle predicate, whose public coding interface uses `Fin` variables.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {r m l : ℕ} {w : (Fin r → D) → D}

theorem System.nativeCover_pathCycle_irreducible
    (B : ClosedDomains (X := X) w) (P : System X (fun x => (B.domains x : Set D)) m)
    (S : ReductionStrategy P.toScoped w)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (parent : Y → X) (Q : System Y (fun y => (B.domains (parent y) : Set D)) l)
    (hcover : ExpandedCovering P parent Q) :
    Q.IsPathCycleConsistent ∧ Q.toScoped.IsIrreducible := by
  classical
  have hne : P.toScoped.NonemptyDomains := by
    intro x hx
    have h:=S.nonempty 0 x hx
    rw [S.initial] at h
    exact h
  have hone : P.toScoped.IsOneConsistent := by
    have h:=S.oneConsistent 0
    rw [S.initial] at h
    exact h
  letI (x : X) : Nonempty (B.domains x : Set D):=
    ⟨⟨Classical.choose (hne x (Finset.mem_univ _)),
      Classical.choose_spec (hne x (Finset.mem_univ _))⟩⟩
  let T:=P.toScoped.initialStrategy B rfl hone hne S.nullary
  have hcanonicalCycle : (P.toScoped.domainSystem B).IsPathCycleConsistent:=
    (P.direct_toScoped_domainSystem_cover B).path_cycle hinj hcycle
  let C : NativeCanonicalCover P.toScoped (T.stages 0):={
    Variables:=Y
    finite:=inferInstance
    decidableEq:=inferInstance
    parent:=fun y => P.scopedVariableEquiv.symm (parent y)
    count:=l
    system:=Q
    covering:=(P.canonical_domainSystem_covers_native B hinj).trans hcover }
  exact ⟨hcover.path_cycle hinj hcycle,
    T.canonicalCoverStrategy_irreducible hcanonicalCycle hirr C⟩

theorem System.nativeCover_numbered_consistency {N : ℕ}
    (B : ClosedDomains (X := X) w) (P : System X (fun x => (B.domains x : Set D)) m)
    (S : ReductionStrategy P.toScoped w)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (parent : Y → X) (Q : System Y (fun y => (B.domains (parent y) : Set D)) l)
    (hcover : ExpandedCovering P parent Q) (e : Y≃Fin N) :
    (Q.renameVariables e).toScoped.IsCycleConsistent ∧
      (Q.renameVariables e).toScoped.IsIrreducible := by
  have hrenamed:=P.nativeCover_pathCycle_irreducible B S hinj hcycle hirr
    (fun z => parent (e.symm z)) (Q.renameVariables e) (hcover.rename_target e)
  exact ⟨(Q.renameVariables e).toScoped_cycleConsistent hrenamed.1,hrenamed.2⟩

end ImpDichotomy.CSP.Heterogeneous
