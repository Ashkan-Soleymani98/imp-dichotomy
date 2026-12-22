import ImpDichotomy.Complexity.MachineScopedInstanceProjection
import ImpDichotomy.Complexity.MachinePartitionFiberDomains
import ImpDichotomy.CSP.IrreducibilityRecursiveInputs

/-! # Actual strictly smaller irreducibility fibre inputs

The full projected scoped constraints and pinned matching-class domains are
constructed by checked machines. The typed source agreement is representation
exact: every projected row and every retained constraint has the source finite
table semantics. No recursive decision, execution bound, or supplied list of
fibre instances is a premise of these machine certificates.
-/

namespace ImpDichotomy.Complexity.IrreducibilityFiberMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {k m n : ℕ}

abbrev Base := IrreducibilityQueryMachine.Query (D := D) (k := k) × ScopedInstanceMachine.Data (D := D)
def baseEncoding := ProductMachine.encoding (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D))
def preparedEncoding := ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) (PartitionUpdateMachine.stateEncoding (D := D) (k := k))
def encoding := ProductMachine.encoding (baseEncoding (D := D) (k := k)) (singletonEncoding D)

noncomputable def state (data : Base (D := D) (k := k)) : PartitionUpdateMachine.State (D := D) (k := k) :=
  (RootPartitionMachine.propagate (data.1.1,(PartitionEdgeMachine.edges (data.2.2.2,data.2.2.1),data.2.2.1))).1

noncomputable def stateComputableInPolyTime :
    TM2ComputableInPolyTime (baseEncoding (D := D) (k := k)) (PartitionUpdateMachine.stateEncoding (D := D) (k := k)) state := by
  have hq := productFirstTotalComputableInPolyTime (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D))
  have hr := MachineComposition.comp hq (productFirstTotalComputableInPolyTime (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)) finEncodingNatBool)
  have hdata := productSecondTotalComputableInPolyTime (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D))
  have ht := MachineComposition.comp hdata (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have he := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hd) (PartitionEdgeMachine.computableInPolyTime (D := D))
  have hp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator he hd)) (RootPartitionMachine.computableInPolyTime (D := D) (k := k))
  exact MachineComposition.comp hp (productFirstTotalComputableInPolyTime (PartitionUpdateMachine.stateEncoding (D := D) (k := k)) finEncodingNatBool)

noncomputable def prepare (data : Base (D := D) (k := k)) : ScopedInstanceMachine.Data (D := D) × PartitionUpdateMachine.State (D := D) (k := k) :=
  (ScopedInstanceMachine.project (data.2,PartitionAssignedVariablesMachine.assigned (data.2.1,state data)),state data)

noncomputable def prepareComputableInPolyTime :
    TM2ComputableInPolyTime (baseEncoding (D := D) (k := k)) (preparedEncoding (D := D) (k := k)) prepare := by
  have hdata := productSecondTotalComputableInPolyTime (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D))
  have hv := MachineComposition.comp hdata (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have ha := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv (stateComputableInPolyTime (D := D) (k := k)))
    (PartitionAssignedVariablesMachine.computableInPolyTime (D := D) (k := k))
  have hp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdata ha) (ScopedInstanceMachine.projectComputableInPolyTime (D := D))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hp stateComputableInPolyTime

noncomputable def fiber (data : Base (D := D) (k := k) × D) : ScopedInstanceMachine.Data (D := D) :=
  let p:=prepare data.1
  (p.1.1,(PartitionFiberDomainsMachine.domains (p.1.2.1,(p.1.1,(p.2,(data.1.1.2,data.2)))),p.1.2.2))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D)) fiber := by
  have hbase := productFirstTotalComputableInPolyTime (baseEncoding (D := D) (k := k)) (singletonEncoding D)
  have ha := productSecondTotalComputableInPolyTime (baseEncoding (D := D) (k := k)) (singletonEncoding D)
  have hp := MachineComposition.comp hbase (prepareComputableInPolyTime (D := D) (k := k))
  have hraw := MachineComposition.comp hp (productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (PartitionUpdateMachine.stateEncoding (D := D) (k := k)))
  have hs := MachineComposition.comp hp (productSecondTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (PartitionUpdateMachine.stateEncoding (D := D) (k := k)))
  have hv := MachineComposition.comp hraw (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have ht := MachineComposition.comp hraw (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hq := MachineComposition.comp hbase (productFirstTotalComputableInPolyTime (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D)))
  have hx := MachineComposition.comp hq (productSecondTotalComputableInPolyTime (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)) finEncodingNatBool)
  have hdomains := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs
        (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx ha)))) (PartitionFiberDomainsMachine.computableInPolyTime (D := D) (k := k))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdomains hc)

def labelBound (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (q : CSP.IrreducibilityQuery domain w P hP) : q.1.2.val.number≤k :=
  q.1.2.val.number_le_card.trans (by simpa only [Fintype.card_congr domain,Fintype.card_fin] using Finset.card_le_univ (P.domains q.1.1.val))

theorem state_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (q : CSP.IrreducibilityQuery domain w P hP) :
    state (IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P)=
      PartitionUpdateMachine.eraseState (CSP.propagatedPartitionState P hP q.1.1 q.1.2.val.partition) (labelBound domain w P hP q) := by
  change (RootPartitionMachine.propagate
    ((q.1.1.val.val,FinitePartitionMachine.pad q.1.2.val.partition (labelBound domain w P hP q)),
      (PartitionEdgeMachine.edges (P.constraints.map ScopedTableMachine.eraseConstraint,List.ofFn P.domains),List.ofFn P.domains))).1=_
  rw [PartitionEdgeMachine.edges_canonical P hP,RootPartitionMachine.propagate_canonical]
  rfl

theorem prepared_represents (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (q : CSP.IrreducibilityQuery domain w P hP) :
    ScopedInstanceMachine.Represents (CSP.propagatedProjection P hP q.1.1 q.1.2.val.partition)
      (prepare (IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P)).1 := by
  rw [prepare,state_canonical]
  change ScopedInstanceMachine.Represents _ (ScopedInstanceMachine.project
    (ScopedInstanceMachine.canonical P,PartitionAssignedVariablesMachine.assigned
      (ScopedTableMachine.scopeData P.vars,PartitionUpdateMachine.eraseState _ _)))
  rw [PartitionAssignedVariablesMachine.assigned_canonical]
  exact ScopedInstanceMachine.project_represents P _ (ScopedInstanceMachine.canonical_represents P) _

theorem fiber_represents (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (q : CSP.IrreducibilityQuery domain w P hP) (a : D) (ha : a∈P.domains q.variable.val) :
    ScopedInstanceMachine.Represents (q.fiberInstance a ha)
      (fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a)) := by
  let Q:=CSP.propagatedProjection P hP q.1.1 q.1.2.val.partition
  let H:=CSP.propagatedPartitionState P hP q.1.1 q.1.2.val.partition
  let F:=CSP.propagatedFamily P hP q.1.1 q.1.2.val.partition
  have hF : ∀x : Q.vars,H x.val=some (F x) := fun x => P.assignedFamily_state H x
  have hp:=prepared_represents domain w P hP q
  have hs : (prepare (IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P)).2=
      PartitionUpdateMachine.eraseState H (labelBound domain w P hP q) := state_canonical domain w P hP q
  refine ⟨hp.1,?_,hp.2.2⟩
  change PartitionFiberDomainsMachine.domains _=List.ofFn (Q.pinnedFiberDomains F q.2 a ha)
  rw [hp.1,hp.2.1,hs]
  exact PartitionFiberDomainsMachine.domains_canonical Q H F hF q.2 a ha (labelBound domain w P hP q)

theorem fiber_strictly_smaller (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (q : CSP.IrreducibilityQuery domain w P hP) (a : D) (ha : a∈P.domains q.variable.val) :
    (q.fiberInstance a ha).maxDomainSize<P.maxDomainSize := q.fiber_maxDomainSize_lt a ha

end ImpDichotomy.Complexity.IrreducibilityFiberMachine
