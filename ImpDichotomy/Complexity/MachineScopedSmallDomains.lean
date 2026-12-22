import ImpDichotomy.Complexity.IrreducibilityRepresentationCorrectness

/-! # Actual singleton-domain base guard for every represented input -/

namespace ImpDichotomy.Complexity.ScopedSmallDomainsMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def smallAt (data : ℕ×List (Finset D)) : Bool :=
  decide ((DomainTableMachine.lookup data).card≤1)

noncomputable def smallAtComputableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D))) finEncodingBoolBool smallAt :=
  MachineComposition.comp (DomainTableMachine.lookupComputableInPolyTime (D := D))
    (FinitePredicateMachine.computableInPolyTime (DomainTableMachine.elementEncoding (D := D))
      (fun S : Finset D => decide (S.card≤1)))

def check (raw : ScopedInstanceMachine.Data (D := D)) : Bool :=
  raw.1.all (fun x => smallAt (x,raw.2.1))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool check := by
  have hv := productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hd)
    (ContextBooleanScanMachine.allComputableInPolyTime finEncodingNatBool (DomainTableMachine.encoding (D := D))
      smallAt smallAtComputableInPolyTime)

theorem check_represents (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    check raw=true ↔ P.maxDomainSize≤1 := by
  simp only [check,hraw.1,hraw.2.1,ScopedTableMachine.scopeData,List.all_map,
    Function.comp_def,smallAt,DomainTableMachine.lookup_ofFn,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    apply Finset.sup_le
    intro x hx
    exact h ⟨x,hx⟩ (finiteScopeEnumeration_complete _ _)
  · intro h x _
    exact (Finset.le_sup (f := fun y => (P.domains y).card) x.property).trans h

def withBase (large : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) : Bool :=
  if check raw then ScopedBaseCaseMachine.check raw else large raw

noncomputable def withBaseComputableInPolyTime (large : ScopedInstanceMachine.Data (D := D)→Bool)
    (hlarge : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool large) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool (withBase large) :=
  ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator
    computableInPolyTime ScopedBaseCaseMachine.computableInPolyTime hlarge

theorem withBase_correct (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (large : ScopedInstanceMachine.Data (D := D)→Bool)
    (hlarge : 1<P.maxDomainSize → (large raw=true ↔ P.Solutions.Nonempty)) :
    withBase large raw=true ↔ P.Solutions.Nonempty := by
  by_cases hs : P.maxDomainSize≤1
  · have hc := (check_represents P raw hraw).mpr hs
    simpa only [withBase,hc,if_true] using ScopedBaseCaseMachine.check_of_represents P raw hraw hs
  · have hc : check raw=false := Bool.eq_false_iff.mpr
      (fun h => hs ((check_represents P raw hraw).mp h))
    simpa only [withBase,hc,Bool.false_eq_true,if_false] using hlarge (by omega)

end ImpDichotomy.Complexity.ScopedSmallDomainsMachine
