import ImpDichotomy.Complexity.MachinePartitionAssignedVariables

/-! # Actual full irreducibility query-list construction

The program constructs the ordered source edges from explicit scoped tables,
enumerates the actual maximal root partitions, propagates each root, and
emits every assigned projected variable in canonical order. This construction
has an unconditional polynomial finite-TM2 certificate. Recursive decisions
and the subsequent fibre-input writer are separate operations.
-/

namespace ImpDichotomy.Complexity.IrreducibilityQueryMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {k m n : ℕ}

abbrev Data := List ℕ × (List (Finset D) × List (ScopedTableMachine.ConstraintData (D := D)))
abbrev Query := IrreducibilityRootMachine.Root (D := D) (k := k) × ℕ
def encoding := ProductMachine.encoding FiniteSupportMachine.encoding
  (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
def queryEncoding := ProductMachine.encoding (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)) finEncodingNatBool
def outputEncoding := FoldMachine.listEncoding (queryEncoding (D := D) (k := k))
def contextEncoding := ProductMachine.encoding FiniteSupportMachine.encoding
  (ProductMachine.encoding (PartitionPropagationMachine.edgesEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
def entryEncoding := ProductMachine.encoding (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)) (contextEncoding (D := D))

def atRoot (data : IrreducibilityRootMachine.Root (D := D) (k := k) ×
    (List ℕ × (List (PartitionUpdateMachine.Edge (D := D)) × List (Finset D)))) : List (Query (D := D) (k := k)) :=
  (PartitionAssignedVariablesMachine.assigned (data.2.1,(RootPartitionMachine.propagate (data.1,data.2.2)).1)).map
    (fun x => (data.1,x))

noncomputable def atRootComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D) (k := k)) (outputEncoding (D := D) (k := k)) atRoot := by
  have hr := productFirstTotalComputableInPolyTime (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)) (contextEncoding (D := D))
  have ht := productSecondTotalComputableInPolyTime (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)) (contextEncoding (D := D))
  have hv := MachineComposition.comp ht (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (PartitionPropagationMachine.edgesEncoding (D := D)) (DomainTableMachine.encoding (D := D))))
  have hctx := MachineComposition.comp ht (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (PartitionPropagationMachine.edgesEncoding (D := D)) (DomainTableMachine.encoding (D := D))))
  have hp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hctx)
    (RootPartitionMachine.computableInPolyTime (D := D) (k := k))
  have hs := MachineComposition.comp hp (productFirstTotalComputableInPolyTime (PartitionUpdateMachine.stateEncoding (D := D) (k := k)) finEncodingNatBool)
  have ha := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hs)
    (PartitionAssignedVariablesMachine.computableInPolyTime (D := D) (k := k))
  have hpair := productSwapComputableInPolyTime finEncodingNatBool (IrreducibilityRootMachine.rootEncoding (D := D) (k := k))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hr)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool (queryEncoding (D := D) (k := k))
      (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)) Prod.swap hpair)

noncomputable def queries (domain : D ≃ Fin k) (w : (Fin m → D) → D) (data : Data (D := D)) : List (Query (D := D) (k := k)) :=
  let edges:=PartitionEdgeMachine.edges (data.2.2,data.2.1)
  let roots:=IrreducibilityRootMachine.roots domain w (data.1,data.2.1)
  roots.flatMap (fun root => atRoot (root,(data.1,(edges,data.2.1))))

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (encoding (D := D)) (outputEncoding (D := D) (k := k)) (queries domain w) := by
  have hv := productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have he := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hd) (PartitionEdgeMachine.computableInPolyTime (D := D))
  have hr := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hd)
    (IrreducibilityRootMachine.computableInPolyTime domain w)
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator he hd)
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hctx)
    (encodedListMapWithContextComputableInPolyTime (IrreducibilityRootMachine.rootEncoding (D := D) (k := k))
      (outputEncoding (D := D) (k := k)) (contextEncoding (D := D)) atRoot atRootComputableInPolyTime)
  simpa only [Function.comp_def,List.flatMap_def,queries] using MachineComposition.comp hm
    (ListFlattenMachine.computableInPolyTime (queryEncoding (D := D) (k := k)))

theorem atRoot_canonical (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (root : P.vars)
    {t : ℕ} (F : CSP.FinitePartition (P.domains root.val) t) (htk : t≤k) :
    atRoot ((root.val.val,FinitePartitionMachine.pad F htk),(ScopedTableMachine.scopeData P.vars,
      ((CSP.actualPartitionEdges P hP).map PartitionUpdateMachine.eraseEdge,List.ofFn P.domains)))=
      (ScopedTableMachine.scopeData (CSP.propagatedProjection P hP root F).vars).map
        (fun x => ((root.val.val,FinitePartitionMachine.pad F htk),x)) := by
  rw [atRoot,RootPartitionMachine.propagate_canonical,PartitionAssignedVariablesMachine.assigned_projection]
  rfl

def eraseQuery (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (q : CSP.IrreducibilityQuery domain w P hP) : Query (D := D) (k := k) :=
  (IrreducibilityRootMachine.eraseRoot domain w P q.1,q.2.val.val)

theorem queries_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) :
    queries domain w (ScopedTableMachine.scopeData P.vars,(List.ofFn P.domains,P.constraints.map ScopedTableMachine.eraseConstraint))=
      (CSP.irreducibilityQueries domain w P hP).map (eraseQuery domain w P hP) := by
  rw [queries,PartitionEdgeMachine.edges_canonical P hP]
  change (IrreducibilityRootMachine.roots domain w
    ((finiteScopeEnumeration P.vars).map (fun x => x.val.val),List.ofFn P.domains)).flatMap _=_
  rw [IrreducibilityRootMachine.roots_canonical]
  simp only [List.flatMap_map,CSP.irreducibilityQueries,List.map_flatMap,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro r _
  unfold IrreducibilityRootMachine.eraseRoot
  rw [atRoot_canonical P hP]
  simp only [ScopedTableMachine.scopeData,List.map_map,Function.comp_def,eraseQuery,CSP.irreducibilityScope,
    IrreducibilityRootMachine.eraseRoot]

theorem queries_length_le (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) :
    (queries domain w (ScopedTableMachine.scopeData P.vars,(List.ofFn P.domains,P.constraints.map ScopedTableMachine.eraseConstraint))).length≤n^2*2^(k*k) := by
  rw [queries_canonical,List.length_map]
  exact CSP.irreducibilityQueries_length_le domain w P hP

end ImpDichotomy.Complexity.IrreducibilityQueryMachine
