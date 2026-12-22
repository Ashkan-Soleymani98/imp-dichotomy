import ImpDichotomy.Complexity.MachineInitialPairs
import ImpDichotomy.Complexity.MachinePairPropagation

/-! # Actual stabilized pairs and diagonal domain extraction -/

namespace ImpDichotomy.Complexity.CycleDomainsMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

noncomputable def pairs (Γ : Language D) (data : ArcPassMachine.Context (D := D)) : PairTableMachine.Matrix (D := D) :=
  (PairPropagationMachine.stabilize (InitialPairsMachine.initial Γ data)).1

noncomputable def pairsComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (ArcPassMachine.encoding (D := D)) (PairTableMachine.encoding (D := D)) (pairs Γ) :=
  MachineComposition.comp (MachineComposition.comp (InitialPairsMachine.computableInPolyTime Γ)
    (PairPropagationMachine.computableInPolyTime (D := D)))
    (productFirstTotalComputableInPolyTime (PairTableMachine.encoding (D := D)) finEncodingNatBool)

def keepEncoding := ProductMachine.encoding (singletonEncoding D)
  (ProductMachine.encoding finEncodingNatBool (PairTableMachine.encoding (D := D)))

def keep (data : D × (ℕ × PairTableMachine.Matrix (D := D))) : Bool :=
  decide ((data.1,data.1)∈PairTableMachine.lookup ((data.2.1,data.2.1),data.2.2))

noncomputable def keepComputableInPolyTime :
    TM2ComputableInPolyTime (keepEncoding (D := D)) finEncodingBoolBool keep := by
  have ha := productFirstTotalComputableInPolyTime (singletonEncoding D)
    (ProductMachine.encoding finEncodingNatBool (PairTableMachine.encoding (D := D)))
  have ht := productSecondTotalComputableInPolyTime (singletonEncoding D)
    (ProductMachine.encoding finEncodingNatBool (PairTableMachine.encoding (D := D)))
  have hx := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool (PairTableMachine.encoding (D := D)))
  have hm := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool (PairTableMachine.encoding (D := D)))
  have hs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hx) hm) (PairTableMachine.lookupComputableInPolyTime (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hs)
    (FinitePredicateMachine.computableInPolyTime (ProductMachine.encoding (singletonEncoding D)
      (DomainTableMachine.elementEncoding (D := D × D))) (fun p : D × Finset (D × D) => decide ((p.1,p.1)∈p.2)))

def cellEncoding := ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D))
  (ProductMachine.encoding finEncodingNatBool (PairTableMachine.encoding (D := D)))

noncomputable def cell (data : Finset D × (ℕ × PairTableMachine.Matrix (D := D))) : Finset D :=
  (data.1.toList.filter (fun a => keep (a,data.2))).toFinset

noncomputable def cellComputableInPolyTime :
    TM2ComputableInPolyTime (cellEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D)) cell := by
  have hs := productFirstTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (ProductMachine.encoding finEncodingNatBool (PairTableMachine.encoding (D := D)))
  have hc := productSecondTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (ProductMachine.encoding finEncodingNatBool (PairTableMachine.encoding (D := D)))
  have hl := MachineComposition.comp hs (finiteInputFunctionComputableInPolyTime
    (FoldMachine.listEncoding (singletonEncoding D)) .separator (fun S : Finset D => S.toList))
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hc)
    (ContextFilterMachine.computableInPolyTime (singletonEncoding D)
      (ProductMachine.encoding finEncodingNatBool (PairTableMachine.encoding (D := D))) keep keepComputableInPolyTime)
  exact MachineComposition.comp hf (DomainTableMachine.collectComputableInPolyTime (D := D))

noncomputable def diagonals (data : List (Finset D) × PairTableMachine.Matrix (D := D)) : List (Finset D) :=
  IndexedContextMapMachine.mapFrom cell data.2 0 data.1

noncomputable def diagonalsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (DomainTableMachine.encoding (D := D))
      (PairTableMachine.encoding (D := D))) (DomainTableMachine.encoding (D := D)) diagonals :=
  IndexedContextMapMachine.computableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (DomainTableMachine.elementEncoding (D := D)) (PairTableMachine.encoding (D := D)) cell cellComputableInPolyTime

noncomputable def domains (Γ : Language D) (data : ArcPassMachine.Context (D := D)) : List (Finset D) :=
  diagonals (data.2,pairs Γ data)

noncomputable def computableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (ArcPassMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D)) (domains Γ) :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productSecondTotalComputableInPolyTime ArcPassMachine.constraintsEncoding (DomainTableMachine.encoding (D := D)))
    (pairsComputableInPolyTime Γ)) diagonalsComputableInPolyTime

theorem pairs_canonical {Γ : Language D} {n : ℕ} (P : Instance Γ (Fin n)) (domains : CSP.Domains (Fin n) D) :
    pairs Γ (P.constraints.map BinaryInput.Unbounded.eraseConstraint,List.ofFn domains)=PairTableMachine.canonical (CSP.cyclePairs P domains) := by
  rw [pairs,InitialPairsMachine.initial_canonical,PairPropagationMachine.stabilize_canonical]
  rfl

omit [Fintype D] in
theorem diagonals_canonical {n : ℕ} (domains : CSP.Domains (Fin n) D) (R : CSP.PairNetwork (Fin n) D) :
    diagonals (List.ofFn domains,PairTableMachine.canonical R)=
      List.ofFn (fun x => (domains x).filter (fun a => (a,a)∈R (x,x))) := by
  rw [diagonals,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext x
  apply Finset.ext
  intro a
  simp only [cell,List.mem_toFinset,List.mem_filter,Finset.mem_toList,keep,Nat.zero_add,
    PairTableMachine.lookup_canonical,decide_eq_true_eq,Finset.mem_filter]

theorem domains_canonical {Γ : Language D} {n : ℕ} (P : Instance Γ (Fin n)) (initial : CSP.Domains (Fin n) D) :
    domains Γ (P.constraints.map BinaryInput.Unbounded.eraseConstraint,List.ofFn initial)=List.ofFn (CSP.cycleDomains P initial) := by
  rw [domains,pairs_canonical,diagonals_canonical]
  rfl

end ImpDichotomy.Complexity.CycleDomainsMachine
