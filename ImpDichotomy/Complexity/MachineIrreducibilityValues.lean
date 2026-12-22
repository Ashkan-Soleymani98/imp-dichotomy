import ImpDichotomy.Complexity.MachineIrreducibilityCalls

/-! # Actual recursive-answer aggregation for one irreducibility query

The recursive function is an explicit total machine on the complete raw
scoped-instance encoding. Its actual polynomial certificate is required on
all raw arrays. Semantic agreement is only required on the literal fibre
inputs; no abstract running-time oracle is introduced.
-/

namespace ImpDichotomy.Complexity.IrreducibilityValueMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {k m n : ℕ}

noncomputable def test (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (data : D × IrreducibilityFiberMachine.Base (D := D) (k := k)) : Bool :=
  solve (IrreducibilityFiberMachine.fiber (data.2,data.1))

noncomputable def testComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding D) (IrreducibilityFiberMachine.baseEncoding (D := D) (k := k)))
      finEncodingBoolBool (test solve) :=
  MachineComposition.comp (MachineComposition.comp
    (productSwapComputableInPolyTime (singletonEncoding D) (IrreducibilityFiberMachine.baseEncoding (D := D) (k := k)))
    (IrreducibilityFiberMachine.computableInPolyTime (D := D) (k := k))) hsolve

noncomputable def possible (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (data : IrreducibilityFiberMachine.Base (D := D) (k := k)) : Finset D :=
  ((DomainTableMachine.lookup (data.1.2,data.2.2.1)).toList.filter (fun a => test solve (a,data))).toFinset

noncomputable def computableInPolyTime (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (IrreducibilityFiberMachine.baseEncoding (D := D) (k := k))
      (DomainTableMachine.elementEncoding (D := D)) (possible solve) := by
  have hq := productFirstTotalComputableInPolyTime (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D))
  have hx := MachineComposition.comp hq (productSecondTotalComputableInPolyTime (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)) finEncodingNatBool)
  have hraw := productSecondTotalComputableInPolyTime (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D))
  have ht := MachineComposition.comp hraw (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hd) (DomainTableMachine.lookupComputableInPolyTime (D := D))
  have hv := MachineComposition.comp hs (finiteInputFunctionComputableInPolyTime (ScopedTableMachine.tupleEncoding (D := D)) .separator (fun S : Finset D => S.toList))
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (idComputableInPolyTime (IrreducibilityFiberMachine.baseEncoding (D := D) (k := k))))
    (ContextFilterMachine.computableInPolyTime (singletonEncoding D) (IrreducibilityFiberMachine.baseEncoding (D := D) (k := k))
      (test solve) (testComputableInPolyTime solve hsolve))
  exact MachineComposition.comp hf (DomainTableMachine.collectComputableInPolyTime (D := D))

theorem mem_possible (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (data : IrreducibilityFiberMachine.Base (D := D) (k := k)) (a : D) :
    a∈possible solve data ↔ a∈DomainTableMachine.lookup (data.1.2,data.2.2.1) ∧
      solve (IrreducibilityFiberMachine.fiber (data,a))=true := by
  simp only [possible,List.mem_toFinset,List.mem_filter,Finset.mem_toList,test]

theorem possible_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (q : CSP.IrreducibilityQuery domain w P hP) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (answer : CSP.ScopedInstance (Fin n) D → Bool)
    (hanswer : ∀a (ha : a∈P.domains q.variable.val),
      solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a))=
        answer (q.fiberInstance a ha)) :
    possible solve (IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P)=q.values answer := by
  apply Finset.ext
  intro a
  rw [mem_possible]
  have hl : DomainTableMachine.lookup ((IrreducibilityQueryMachine.eraseQuery domain w P hP q).2,
      (ScopedInstanceMachine.canonical P).2.1)=P.domains q.variable.val :=
    DomainTableMachine.lookup_ofFn P.domains q.2.val
  rw [hl]
  simp only [CSP.IrreducibilityQuery.values,CSP.propagatedPossibleValues,CSP.ScopedInstance.possibleValuesViaFibers,
    Finset.mem_image,Finset.mem_filter,Finset.mem_attach,true_and]
  constructor
  · rintro ⟨ha,hsolve⟩
    exact ⟨⟨a,ha⟩,by simpa only [hanswer a ha] using hsolve,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b.property,by simpa only [hanswer b.val b.property] using hb⟩

theorem possible_subset (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (data : IrreducibilityFiberMachine.Base (D := D) (k := k)) :
    possible solve data⊆DomainTableMachine.lookup (data.1.2,data.2.2.1) := fun a ha => (mem_possible solve data a).mp ha |>.1

end ImpDichotomy.Complexity.IrreducibilityValueMachine
