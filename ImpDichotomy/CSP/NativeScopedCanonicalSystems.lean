import ImpDichotomy.CSP.NativePhysicalSystems
import ImpDichotomy.CSP.ReindexedCrucialSystems
import ImpDichotomy.CSP.NativeCrucialEquivalences
import ImpDichotomy.CSP.NativeScopedSystems
import ImpDichotomy.CSP.ScopedDomainSystems
import ImpDichotomy.CSP.CrucialSystemEquality

/-! # Exact canonical system identities for a native scoped adapter

Declared variables are the literal full finite subtype, and constraint
positions are the actual positions of the adapter's ofFn list. Their
explicit equivalences identify the canonical domain system with the
native physical system, retaining every declared name and nullary table.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra ScopedInstance

instance nativeRenamed_indexDecidableEq {V W : Type} {E : V → Type} {k : ℕ}
    (P : System V E k) [∀ j, DecidableEq (P.constraint j).Index] (e : V≃W) (j : Fin k) :
    DecidableEq ((P.renameVariables e).constraint j).Index :=
  inferInstanceAs (DecidableEq (P.constraint j).Index)

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {m : ℕ} {A : X → Finset D}

def System.scopedVariableEquiv (P : System X (fun x => (A x : Set D)) m) : P.toScoped.vars≃X where
  toFun := Subtype.val
  invFun x := ⟨x,Finset.mem_univ _⟩
  left_inv x := Subtype.ext rfl
  right_inv _ := rfl

def System.scopedIndexEquiv (P : System X (fun x => (A x : Set D)) m) :
    Fin m≃Fin P.toScoped.constraints.length where
  toFun j := ⟨j.val,by simpa only [System.toScoped,List.length_ofFn] using j.isLt⟩
  invFun j := ⟨j.val,by simpa only [System.toScoped,List.length_ofFn] using j.isLt⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

theorem System.get_scopedIndex (P : System X (fun x => (A x : Set D)) m) (j : Fin m) :
    P.toScoped.constraints.get (P.scopedIndexEquiv j)=(P.constraint j).toScoped := by
  simp [System.toScoped,scopedIndexEquiv]

variable {r : ℕ} {w : (Fin r → D) → D} {B : ClosedDomains (X := X) w}

theorem System.canonical_reindexed_eq_physical
    (P : System X (fun x => (B.domains x : Set D)) m) :
    (P.toScoped.domainSystem B).reindexConstraints P.scopedIndexEquiv=
      P.physicalSystem.renameVariables P.scopedVariableEquiv.symm := by
  unfold System.reindexConstraints System.renameVariables
  congr 1
  funext j
  let encode (c : ScopedConstraint X D) :
      Constraint P.toScoped.vars (fun x => (B.domains x.val : Set D)) := {
    Index := c.scope
    enumeration := inferInstance
    scope := fun x => ⟨x.val,Finset.mem_univ _⟩
    relation := {a | (fun x => (a x).val)∈c.table}
  }
  change encode (P.toScoped.constraints.get (P.scopedIndexEquiv j))=_
  rw [P.get_scopedIndex j]
  rfl

theorem System.IsCrucial.toScoped_domainSystem
    {P : System X (fun x => (B.domains x : Set D)) m}
    [∀ j, DecidableEq (P.constraint j).Index] (T : ClosedDomains (X := X) w)
    (hcr : P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x))
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) :
    (P.toScoped.domainSystem B).IsCrucial (P.toScoped.domainOperations B)
      (fun x => B.relative T x.val) := by
  have hphysical := hcr.physicalSystem hinj
  have hrenamed := hphysical.renameVariables P.scopedVariableEquiv.symm
  have hreindexed : ((P.toScoped.domainSystem B).reindexConstraints P.scopedIndexEquiv).IsCrucial
      (P.toScoped.domainOperations B) (fun x => B.relative T x.val) :=
    hrenamed.of_system_eq P.canonical_reindexed_eq_physical.symm
  exact ((P.toScoped.domainSystem B).reindexConstraints_crucial_iff P.scopedIndexEquiv
    (P.toScoped.domainOperations B) (fun x => B.relative T x.val)).mp hreindexed

theorem System.parallelogram_of_toScoped_domainSystem
    (P : System X (fun x => (B.domains x : Set D)) m)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hpara : ∀ j, Relations.HasParallelogramProperty ((P.toScoped.domainSystem B).constraint j).relation) :
    ∀ j, Relations.HasParallelogramProperty (P.constraint j).relation := by
  have hphysical : ∀ j, Relations.HasParallelogramProperty
      ((P.physicalSystem.renameVariables P.scopedVariableEquiv.symm).constraint j).relation :=
    Eq.mp (congrArg (fun Q : System P.toScoped.vars (fun x => (B.domains x.val : Set D)) m =>
      ∀ j, Relations.HasParallelogramProperty (Q.constraint j).relation)
        P.canonical_reindexed_eq_physical)
      (fun j => hpara (P.scopedIndexEquiv j))
  intro j
  apply ((P.constraint j).parallelogram_iff_typedPhysicalRelation (hinj j)).mpr
  exact hphysical j

end ImpDichotomy.CSP.Heterogeneous
