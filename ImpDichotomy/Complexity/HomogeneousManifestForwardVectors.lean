import ImpDichotomy.Complexity.HomogeneousManifestAccumulator
import ImpDichotomy.Complexity.HomogeneousManifestForwardValidation
import ImpDichotomy.Complexity.HomogeneousCircuitInputCorrectness
import ImpDichotomy.Complexity.HomogeneousExpansionCorrectness

/-! # Exact coefficient-vector sum produced by the forward manifest -/

namespace ImpDichotomy.Complexity.HomogeneousManifestForwardVectors

open Algorithm HomogeneousExpansionMachine HomogeneousCircuitMachine
open HomogeneousManifestForwardMachine HomogeneousManifestAccumulator

noncomputable def wordVector (n d : ℕ) (word : Word) : LinearAlgebra.Row (finiteMonomials n d).length :=
  fun j => if MonomialOrderMachine.equalExponents
    (monomialData ((finiteMonomialIndex n d).symm j),word) then 1 else 0

theorem vector_word (n d : ℕ) (word : Word) :
    HomogeneousCircuitInputMachine.vector (word,MonomialCodeMachine.codes d (List.replicate n ()))=
      RationalRowMachine.canonicalRow (wordVector n d word) := by
  rw [HomogeneousCircuitInputMachine.vector,CoefficientPolynomialMachine.codes_ofFn,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  change HomogeneousCircuitInputMachine.coefficient
      (monomialData ((finiteMonomialIndex n d).symm j),word)=RationalCoefficient.ofRat _
  unfold HomogeneousCircuitInputMachine.coefficient wordVector
  split <;> rfl

theorem codes_declarations (d : ℕ) (decls : List Unit) :
    MonomialCodeMachine.codes d decls=MonomialCodeMachine.codes d (List.replicate decls.length ()) :=
  congrArg (MonomialCodeMachine.codes d) (units_eq_replicate decls)

theorem lookup_initial_term (raw : RawInput) (d : ℕ) (t : TermData) (ht : t∈raw.2.2) :
    leafReference (t.2,leaves raw)<(HomogeneousCircuitInputMachine.initial
      (leaves raw,MonomialCodeMachine.codes d raw.1)).length ∧
    lookupRow (HomogeneousCircuitInputMachine.initial (leaves raw,MonomialCodeMachine.codes d raw.1),
      leafReference (t.2,leaves raw))=RationalRowMachine.canonicalRow (wordVector raw.1.length d t.2) := by
  constructor
  · rw [HomogeneousCircuitInputMachine.initial_length]
    have hb:=HomogeneousManifestForwardMachine.leafReference_lt_base raw t ht
    simpa only [base,Nat.add_comm] using hb
  · by_cases hw : t.2=[]
    · rw [leafReference,if_pos hw]
      simp only [lookupRow,HomogeneousCircuitInputMachine.initial,List.getElem?_cons_zero,Option.getD_some]
      rw [codes_declarations d raw.1]
      simpa only [hw] using vector_word raw.1.length d []
    · have hm : t.2∈leaves raw := (mem_leaves_iff raw t.2).mpr ⟨hw,⟨t,ht,rfl⟩⟩
      obtain ⟨i,hi⟩:=List.mem_iff_get.mp hm
      have href : leafReference (t.2,leaves raw)=1+i.val := by
        rw [leafReference,if_neg hw,←hi,ListIndexOfMachine.indexOf_get _ (leaves_nodup raw)]
      rw [href]
      unfold lookupRow HomogeneousCircuitInputMachine.initial
      rw [show 1+i.val=i.val+1 from Nat.add_comm 1 i.val]
      simp only [List.getElem?_cons_succ,List.getElem?_map,List.getElem?_eq_getElem i.isLt,
        Option.map_some,Option.getD_some]
      rw [←List.get_eq_getElem,hi,codes_declarations d raw.1]
      exact vector_word raw.1.length d t.2

theorem gates_sum {w : ℕ} (raw : RawInput) (initial : List Row) (constant : Fin w → ℚ)
    (value : TermData → Fin w → ℚ)
    (hlen : initial.length=1+(leaves raw).length)
    (hzero : lookupRow (initial,0)=RationalRowMachine.canonicalRow constant)
    (hinput : ∀ t∈raw.2.2,leafReference (t.2,leaves raw)< initial.length ∧
      lookupRow (initial,leafReference (t.2,leaves raw))=RationalRowMachine.canonicalRow (value t)) :
    output (((gates raw).map prepareGate,initial),finalReference raw)=
      RationalRowMachine.canonicalRow (sumValues value raw.2.2) := by
  have hfirst : step (prepareGate initialGate,initial)=initial++[RationalRowMachine.canonicalRow (fun _ : Fin w => 0)] := by
    simp only [initialGate,prepareGate,Nat.one_ne_zero,decide_false,Bool.not_false,step,evaluateGate,↓reduceIte,firstRow]
    rw [hzero,scaleRows_canonical,RationalCoefficient.value_rawZero]
    simp only [zero_mul]
  let rows:=initial++[RationalRowMachine.canonicalRow (fun _ : Fin w => 0)]
  have hrlen : rows.length=1+(leaves raw).length+2*0+1 := by
    simp only [rows,List.length_append,List.length_singleton,hlen,Nat.mul_zero,Nat.add_zero]
  have hrsum : lookupRow (rows,1+(leaves raw).length+2*0)=RationalRowMachine.canonicalRow (fun _ : Fin w => 0) := by
    simp only [rows,Nat.mul_zero,Nat.add_zero,←hlen,lookup_append_last]
  have hs:=run_entries (leaves raw) raw.2.2 value initial rows 0 (fun _ : Fin w => 0) hlen
    ⟨[RationalRowMachine.canonicalRow (fun _ : Fin w => 0)],rfl⟩ hrlen hrsum hinput
  unfold output gates
  rw [List.map_cons,run,FoldMachine.fold_cons]
  rw [hfirst]
  simpa only [rows,entries,finalReference,base,Nat.zero_add,zero_add] using hs

theorem vector_write (raw : RawInput) (d : ℕ) :
    vector d (write raw)=RationalRowMachine.canonicalRow
      (sumValues (fun t : TermData => wordVector raw.1.length d t.2) raw.2.2) := by
  change output (((gates raw).map prepareGate,
    HomogeneousCircuitInputMachine.initial (leaves raw,MonomialCodeMachine.codes d raw.1)),finalReference raw)=_
  apply gates_sum raw _ (wordVector raw.1.length d []) _
  · simpa only [Nat.add_comm] using HomogeneousCircuitInputMachine.initial_length (leaves raw) (MonomialCodeMachine.codes d raw.1)
  · simp only [lookupRow,HomogeneousCircuitInputMachine.initial,List.getElem?_cons_zero,Option.getD_some]
    rw [codes_declarations d raw.1]
    exact vector_word raw.1.length d []
  · exact lookup_initial_term raw d

end ImpDichotomy.Complexity.HomogeneousManifestForwardVectors
