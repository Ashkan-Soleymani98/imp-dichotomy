import ImpDichotomy.Complexity.MachineWeakerCoordinateSupport

/-! # The actual simultaneous-weaker-instance coordinate check

The program scans declared binary variable names, computes the exact unary
support returned by recursive pinned queries, and selects the first domain
whose support changed. Only that original domain is updated; original clauses
are retained. The strict weaker instance is used solely for recursive queries.
-/

namespace ImpDichotomy.Complexity.CheckWeakerInstanceMachine

open Turing Computability MachineComposition WeakerCoordinateSupportMachine

variable {D : Type} [Fintype D] [DecidableEq D] {R r : ℕ}

abbrev Selected := Bool×(ℕ×Finset D)
def selectedEncoding := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))

noncomputable def entry (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (data : ℕ×ScopedInstanceMachine.Data (D := D)) : Selected (D := D) :=
  let support := values solve data
  (decide (support≠DomainTableMachine.lookup (data.1,data.2.2.1)),(data.1,support))

noncomputable def entryComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) (selectedEncoding (D := D)) (entry solve) := by
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool (ScopedInstanceMachine.encoding (D := D))
  have hr := productSecondTotalComputableInPolyTime finEncodingNatBool (ScopedInstanceMachine.encoding (D := D))
  have ht := MachineComposition.comp hr (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hold := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hd)
    (DomainTableMachine.lookupComputableInPolyTime (D := D))
  have hv := valuesComputableInPolyTime solve hsolve
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hold)
    (FinitePredicateMachine.computableInPolyTime
      (ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D))
        (DomainTableMachine.elementEncoding (D := D)))
      (fun pair : Finset D×Finset D => decide (pair.1≠pair.2)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hv)

noncomputable def entries (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (raw : ScopedInstanceMachine.Data (D := D)) : List (Selected (D := D)) :=
  raw.1.map (fun x => entry solve (x,raw))

noncomputable def entriesComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (FoldMachine.listEncoding (selectedEncoding (D := D))) (entries solve) := by
  have hx := productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx
    (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))))
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool (selectedEncoding (D := D))
      (ScopedInstanceMachine.encoding (D := D)) (entry solve) (entryComputableInPolyTime solve hsolve))

noncomputable def select (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (raw : ScopedInstanceMachine.Data (D := D)) : Selected (D := D) :=
  (FindFirstMachine.select Prod.fst (false,(0,∅)) (entries solve raw)).2

noncomputable def selectComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (selectedEncoding (D := D)) (select solve) := by
  have hf := productFirstTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have hs := MachineComposition.comp (entriesComputableInPolyTime solve hsolve)
    (FindFirstMachine.computableInPolyTime (selectedEncoding (D := D)) (false,(0,∅)) Prod.fst hf)
  exact MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool (selectedEncoding (D := D)))

noncomputable def decision (w : (Fin r→D)→D) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (raw : ScopedInstanceMachine.Data (D := D)) : Selected (D := D) :=
  select solve (LocalWeakeningMachine.simultaneousStrict (R := R) w raw)

noncomputable def decisionComputableInPolyTime (w : (Fin r→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (selectedEncoding (D := D))
      (decision (R := R) w solve) :=
  MachineComposition.comp (LocalWeakeningMachine.simultaneousStrictComputableInPolyTime w)
    (selectComputableInPolyTime solve hsolve)

def applySelected (data : ScopedInstanceMachine.Data (D := D)×Selected (D := D)) :
    ScopedInstanceMachine.Data (D := D) :=
  if data.2.1 then ScopedDomainUpdateMachine.update (data.1,data.2.2) else data.1

noncomputable def applySelectedComputableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) (selectedEncoding (D := D)))
      (ScopedInstanceMachine.encoding (D := D)) applySelected := by
  let eu := ScopedDomainUpdateMachine.updateEncoding (D := D)
  have hr := productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (selectedEncoding (D := D))
  have hs := productSecondTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (selectedEncoding (D := D))
  have hf := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool eu)
  have hu := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool eu)
  have hy := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hu)
    (ScopedDomainUpdateMachine.computableInPolyTime (D := D))
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator hf hy hr

noncomputable def check (w : (Fin r→D)→D) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (raw : ScopedInstanceMachine.Data (D := D)) : Bool×ScopedInstanceMachine.Data (D := D) :=
  let chosen := decision (R := R) w solve raw
  (chosen.1,applySelected (raw,chosen))

noncomputable def checkComputableInPolyTime (w : (Fin r→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (ProductMachine.encoding finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D)))
      (check (R := R) w solve) := by
  have hd := decisionComputableInPolyTime (R := R) w solve hsolve
  have hf := MachineComposition.comp hd (productFirstTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D))))
  have hu := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))) hd)
    (applySelectedComputableInPolyTime (D := D))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hu

end ImpDichotomy.Complexity.CheckWeakerInstanceMachine
