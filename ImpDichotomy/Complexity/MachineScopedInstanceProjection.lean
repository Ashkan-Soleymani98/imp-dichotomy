import ImpDichotomy.Complexity.ScopedProjectionCorrectness
import ImpDichotomy.Complexity.MachineIrreducibilityQueries

/-! # Actual complete scoped-instance projection

The explicit row representation is preserved under projection, including
source constraint order. This is an exact representation of the typed
source instance, with no chosen ordering of image-table rows as a premise.
-/

namespace ImpDichotomy.Complexity.ScopedInstanceMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

abbrev Data := IrreducibilityQueryMachine.Data (D := D)
abbrev encoding := IrreducibilityQueryMachine.encoding (D := D)

def Represents (P : CSP.ScopedInstance (Fin n) D) (raw : Data (D := D)) : Prop :=
  raw.1=ScopedTableMachine.scopeData P.vars ∧ raw.2.1=List.ofFn P.domains ∧
    List.Forall₂ ScopedTableMachine.Represents P.constraints raw.2.2

noncomputable def canonical (P : CSP.ScopedInstance (Fin n) D) : Data (D := D) :=
  (ScopedTableMachine.scopeData P.vars,(List.ofFn P.domains,P.constraints.map ScopedTableMachine.eraseConstraint))

theorem canonical_represents (P : CSP.ScopedInstance (Fin n) D) : Represents P (canonical P) := by
  refine ⟨rfl,rfl,?_⟩
  change List.Forall₂ ScopedTableMachine.Represents P.constraints (P.constraints.map ScopedTableMachine.eraseConstraint)
  induction P.constraints with
  | nil => exact .nil
  | cons c cs ih => exact .cons (ScopedTableMachine.eraseConstraint_represents c) ih

def project (data : Data (D := D) × List ℕ) : Data (D := D) :=
  (ScopeIntersectionMachine.intersection (data.1.1,data.2),
    (data.1.2.1,ScopedProjectionMachine.constraints (data.1.2.2,(data.1.2.1,data.2))))

noncomputable def projectComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (encoding (D := D)) FiniteSupportMachine.encoding)
      (encoding (D := D)) project := by
  have hraw := productFirstTotalComputableInPolyTime (encoding (D := D)) FiniteSupportMachine.encoding
  have ha := productSecondTotalComputableInPolyTime (encoding (D := D)) FiniteSupportMachine.encoding
  have hv := MachineComposition.comp hraw (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have htail := MachineComposition.comp hraw (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp htail (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp htail (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hvars := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv ha) ScopeIntersectionMachine.computableInPolyTime
  have hcs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd ha)) (ScopedProjectionMachine.constraintsComputableInPolyTime (D := D))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hvars
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hcs)

theorem project_represents (P : CSP.ScopedInstance (Fin n) D) (raw : Data (D := D)) (hraw : Represents P raw) (A : Finset (Fin n)) :
    Represents (P.project A) (project (raw,ScopedTableMachine.scopeData A)) := by
  refine ⟨?_,?_,?_⟩
  · change ScopeIntersectionMachine.intersection (raw.1,ScopedTableMachine.scopeData A)=_
    rw [hraw.1,ScopeIntersectionMachine.intersection_canonical]
    rfl
  · exact hraw.2.1
  · change List.Forall₂ ScopedTableMachine.Represents (P.projectedConstraints A)
      (ScopedProjectionMachine.constraints (raw.2.2,(raw.2.1,ScopedTableMachine.scopeData A)))
    rw [hraw.2.1]
    exact ScopedProjectionMachine.constraints_represents P.constraints raw.2.2 hraw.2.2 P.domains A

end ImpDichotomy.Complexity.ScopedInstanceMachine
