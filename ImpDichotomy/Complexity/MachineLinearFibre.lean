import ImpDichotomy.Complexity.MachineQuotientAssignment
import ImpDichotomy.Complexity.ScopedDomainRestoreCorrectness
import ImpDichotomy.Complexity.LinearFibreSemantics

/-! # Actual named quotient-class fibre input writer

Variable names, current domains and named quotient classes stay on stacks.
Only declared names are replaced; missing class names give the empty subset,
and inactive ambient slots keep their exact original domains. Every original
constraint row, including nullaries, is retained. The represented semantics
is the literal current-domain restriction used by the recursive solver.
-/

namespace ImpDichotomy.Complexity.LinearFibreMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

abbrev Named := List (ℕ × Finset D)
abbrev namedEncoding := QuotientAssignmentMachine.assignmentEncoding (D := D)

def names (xs : Named (D := D)) : List ℕ := xs.map Prod.fst
def classes (xs : Named (D := D)) : List (Finset D) := xs.map Prod.snd

def lookupEncoding := ProductMachine.encoding (namedEncoding (D := D)) finEncodingNatBool

def found (pair : Named (D := D) × ℕ) : Bool × ℕ := ListIndexOfMachine.indexOf (names pair.1,pair.2)

def lookup (pair : Named (D := D) × ℕ) : Finset D :=
  if (found pair).1 then DomainTableMachine.lookup ((found pair).2,classes pair.1) else ∅

noncomputable def namesComputableInPolyTime :
    TM2ComputableInPolyTime (namedEncoding (D := D)) FiniteSupportMachine.encoding names :=
  encodedListMapComputableInPolyTime (QuotientAssignmentMachine.namedEncoding (D := D)) finEncodingNatBool
    Prod.fst (productFirstTotalComputableInPolyTime finEncodingNatBool (singletonEncoding (Finset D)))

noncomputable def classesComputableInPolyTime :
    TM2ComputableInPolyTime (namedEncoding (D := D)) (DomainTableMachine.encoding (D := D)) classes :=
  encodedListMapComputableInPolyTime (QuotientAssignmentMachine.namedEncoding (D := D)) (singletonEncoding (Finset D))
    Prod.snd (productSecondTotalComputableInPolyTime finEncodingNatBool (singletonEncoding (Finset D)))

noncomputable def lookupComputableInPolyTime :
    TM2ComputableInPolyTime (lookupEncoding (D := D)) (singletonEncoding (Finset D)) lookup := by
  have hs:=productFirstTotalComputableInPolyTime (namedEncoding (D := D)) finEncodingNatBool
  have hx:=productSecondTotalComputableInPolyTime (namedEncoding (D := D)) finEncodingNatBool
  have hn:=MachineComposition.comp hs namesComputableInPolyTime
  have hf:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hx) ListIndexOfMachine.natComputableInPolyTime
  have hflag:=MachineComposition.comp hf (productFirstTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hi:=MachineComposition.comp hf (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hc:=MachineComposition.comp hs classesComputableInPolyTime
  have hy:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hc) DomainTableMachine.lookupComputableInPolyTime
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator hflag hy
    (constantEncodedComputableInPolyTime _ (singletonEncoding (Finset D)) ∅)

theorem lookup_mem (xs : Named (D := D)) (hn : (names xs).Nodup) (x : ℕ) (C : Finset D) (hm : (x,C)∈xs) :
    lookup (xs,x)=C := by
  obtain ⟨i,hi,he⟩:=List.getElem_of_mem hm
  let j : Fin (names xs).length := ⟨i,by simpa only [names,List.length_map] using hi⟩
  have hj : (names xs).get j=x := by
    simp only [names,List.get_eq_getElem,List.getElem_map,j,he]
  rw [lookup,found,←hj,ListIndexOfMachine.indexOf_get _ hn j]
  simp only [if_true,DomainTableMachine.lookup,classes,j,List.getElem?_map,List.getElem?_eq_getElem hi,he,Option.map_some,Option.getD_some]

abbrev Context := List ℕ × Named (D := D)
def contextEncoding := ProductMachine.encoding FiniteSupportMachine.encoding (namedEncoding (D := D))
def indexedContextEncoding := ProductMachine.encoding finEncodingNatBool (contextEncoding (D := D))
def entryEncoding := ProductMachine.encoding (singletonEncoding (Finset D)) (indexedContextEncoding (D := D))

def entry (data : Finset D × (ℕ × Context (D := D))) : Finset D :=
  if ListMembershipMachine.contains (data.2.2.1,data.2.1) then lookup (data.2.2.2,data.2.1) else data.1

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D)) (singletonEncoding (Finset D)) entry := by
  have hold:=productFirstTotalComputableInPolyTime (singletonEncoding (Finset D)) (indexedContextEncoding (D := D))
  have hp:=productSecondTotalComputableInPolyTime (singletonEncoding (Finset D)) (indexedContextEncoding (D := D))
  have hx:=MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D)))
  have hc:=MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D)))
  have hv:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (namedEncoding (D := D)))
  have ha:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding (namedEncoding (D := D)))
  have htest:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hx)
    (ListMembershipMachine.containsComputableInPolyTime finEncodingNatBool natEqualityComputableInPolyTime)
  have hy:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hx) lookupComputableInPolyTime
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator htest hy hold

def domains (data : List (Finset D) × Context (D := D)) : List (Finset D) :=
  IndexedContextMapMachine.mapFrom entry data.2 0 data.1

noncomputable def domainsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (contextEncoding (D := D)))
      (DomainTableMachine.encoding (D := D)) domains :=
  IndexedContextMapMachine.computableInPolyTime (singletonEncoding (Finset D)) (singletonEncoding (Finset D))
    (contextEncoding (D := D)) entry entryComputableInPolyTime

def encoding := ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) (namedEncoding (D := D))

def fibre (data : ScopedInstanceMachine.Data (D := D) × Named (D := D)) : ScopedInstanceMachine.Data (D := D) :=
  (data.1.1,(domains (data.1.2.1,(data.1.1,data.2)),data.1.2.2))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (ScopedInstanceMachine.encoding (D := D)) fibre := by
  have hr:=productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (namedEncoding (D := D))
  have ha:=productSecondTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (namedEncoding (D := D))
  have hv:=MachineComposition.comp hr (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have ht:=MachineComposition.comp hr (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd:=MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc:=MachineComposition.comp ht (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hnew:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv ha)) domainsComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnew hc)

def assignment (P : CSP.ScopedInstance (Fin n) D) (φ : P.vars → Finset D) : Named (D := D) :=
  (finiteScopeEnumeration P.vars).map (fun x => (x.val.val,φ x))

@[simp] theorem assignment_names (P : CSP.ScopedInstance (Fin n) D) (φ : P.vars → Finset D) :
    names (assignment P φ)=ScopedTableMachine.scopeData P.vars := by
  simp only [names,assignment,ScopedTableMachine.scopeData,List.map_map,Function.comp_def]

theorem lookup_assignment (P : CSP.ScopedInstance (Fin n) D) (φ : P.vars → Finset D) (x : P.vars) :
    lookup (assignment P φ,x.val.val)=φ x := by
  apply lookup_mem
  · rw [assignment_names]
    exact ScopedPaletteMachine.scopeData_nodup P.vars
  · exact List.mem_map.mpr ⟨x,finiteScopeEnumeration_complete P.vars x,rfl⟩

theorem entry_assignment (P : CSP.ScopedInstance (Fin n) D) (φ : P.vars → Finset D) (x : Fin n) :
    entry (P.domains x,(x.val,(ScopedTableMachine.scopeData P.vars,assignment P φ)))=LinearFibre.domains P φ x := by
  by_cases hx : x∈P.vars
  · have hm : x.val∈ScopedTableMachine.scopeData P.vars :=
      (PartitionAssignedVariablesMachine.mem_scopeData P.vars x.val).mpr ⟨x,hx,rfl⟩
    simp only [entry,ListMembershipMachine.contains,hm,decide_true,if_true,LinearFibre.domains,dif_pos hx]
    exact lookup_assignment P φ ⟨x,hx⟩
  · have hm : x.val∉ScopedTableMachine.scopeData P.vars := by
      intro h
      obtain ⟨y,hy,he⟩:=(PartitionAssignedVariablesMachine.mem_scopeData P.vars x.val).mp h
      exact hx ((Fin.ext he : y=x) ▸ hy)
    simp only [entry,ListMembershipMachine.contains,hm,decide_false,Bool.false_eq_true,if_false,LinearFibre.domains,dif_neg hx]

theorem fibre_represents (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (φ : P.vars → Finset D) :
    ScopedInstanceMachine.Represents (LinearFibre.fibreInstance P φ) (fibre (raw,assignment P φ)) := by
  refine ⟨hraw.1,?_,hraw.2.2⟩
  change domains (raw.2.1,(raw.1,assignment P φ))=List.ofFn (LinearFibre.domains P φ)
  rw [hraw.2.1,hraw.1,domains,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext x
  simpa only [Nat.zero_add] using entry_assignment P φ x

end ImpDichotomy.Complexity.LinearFibreMachine
