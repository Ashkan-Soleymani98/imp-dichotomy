import ImpDichotomy.Algebra.FiniteCongruenceClasses
import ImpDichotomy.CSP.LinearKernel
import ImpDichotomy.Complexity.MachineFiniteEncodedFunction
import ImpDichotomy.Complexity.MachineDomainTables

/-! # Actual fixed finite dictionaries for the literal linear kernels

Each current subset and element is finite program data. The dictionaries use
the exact `linearKernel` of the restricted operation, not a supplied relation.
Nonclosed subsets and out-of-domain elements receive the empty fallback.
-/

namespace ImpDichotomy.Complexity.LinearKernelCodeMachine

open Turing Computability MachineComposition Algebra CSP.AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

def embedding (S : Finset D) : ↥(S : Set D) ↪ D := ⟨Subtype.val,Subtype.val_injective⟩

noncomputable def block (w : (Fin m → D) → D) (S : Finset D) (a : D) : Finset D := by
  classical
  exact if hS : IsSubuniverse w (S : Set D) then
    if ha : a∈S then (linearKernel (restrictedOperation hS)).classCode (embedding S) ⟨a,ha⟩ else ∅
  else ∅

noncomputable def quotientDomain (w : (Fin m → D) → D) (S : Finset D) : Finset (Finset D) := by
  classical
  exact if hS : IsSubuniverse w (S : Set D) then
    (linearKernel (restrictedOperation hS)).classCodes (embedding S) else ∅

theorem block_closed (w : (Fin m → D) → D) (S : Finset D) (hS : IsSubuniverse w (S : Set D)) (a : ↥(S : Set D)) :
    block w S a.val=(linearKernel (restrictedOperation hS)).classCode (embedding S) a := by
  classical
  rw [block,dif_pos hS,dif_pos (show a.val∈S from a.property)]

theorem quotientDomain_closed (w : (Fin m → D) → D) (S : Finset D) (hS : IsSubuniverse w (S : Set D)) :
    quotientDomain w S=(linearKernel (restrictedOperation hS)).classCodes (embedding S) := by
  classical
  simp only [quotientDomain,dif_pos hS]

theorem block_mem (w : (Fin m → D) → D) (S : Finset D) (hS : IsSubuniverse w (S : Set D)) (a : ↥(S : Set D)) :
    block w S a.val∈quotientDomain w S := by
  rw [block_closed w S hS,quotientDomain_closed w S hS]
  exact ((linearKernel (restrictedOperation hS)).mem_classCodes (embedding S) _).mpr ⟨a,rfl⟩

theorem block_nonempty (w : (Fin m → D) → D) (S : Finset D) (hS : IsSubuniverse w (S : Set D)) (a : ↥(S : Set D)) :
    (block w S a.val).Nonempty := by
  rw [block_closed w S hS]
  exact (linearKernel (restrictedOperation hS)).classCode_nonempty (embedding S) a

theorem block_eq_iff (w : (Fin m → D) → D) (S : Finset D) (hS : IsSubuniverse w (S : Set D))
    (a b : ↥(S : Set D)) : block w S a.val=block w S b.val ↔ (linearKernel (restrictedOperation hS)).setoid.r a b := by
  rw [block_closed w S hS,block_closed w S hS]
  exact (linearKernel (restrictedOperation hS)).classCode_eq_iff (embedding S) a b

noncomputable def blockComputableInPolyTime (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D)) (singletonEncoding D))
      (singletonEncoding (Finset D)) (fun data : Finset D × D => block w data.1 data.2) :=
  FiniteEncodedFunctionMachine.computableInPolyTime
    (ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D)) (singletonEncoding D))
    (singletonEncoding (Finset D)) (∅ : Finset D) (∅ : Finset D) (fun data : Finset D × D => block w data.1 data.2)

noncomputable def quotientDomainComputableInPolyTime (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) (singletonEncoding (Finset (Finset D))) (quotientDomain w) :=
  finiteInputFunctionComputableInPolyTime (singletonEncoding (Finset (Finset D))) (∅ : Finset (Finset D)) (quotientDomain w)

noncomputable def operation (w : (Fin m → D) → D) (S : Finset D) (a : Fin m → Finset D) : Finset D := by
  classical
  exact if hS : IsSubuniverse w (S : Set D) then
    if ha : ∀i,a i∈(linearKernel (restrictedOperation hS)).classCodes (embedding S) then
      ((linearKernel (restrictedOperation hS)).classOperation (embedding S) (fun i => ⟨a i,ha i⟩)).val
    else ∅
  else ∅

theorem operation_block (w : (Fin m → D) → D) (S : Finset D) (hS : IsSubuniverse w (S : Set D))
    (a : Fin m → ↥(S : Set D)) :
    operation w S (fun i => block w S (a i).val)=block w S (w (fun i => (a i).val)) := by
  classical
  let c := linearKernel (restrictedOperation hS)
  have hvalid : ∀i,block w S (a i).val∈c.classCodes (embedding S) := by
    intro i
    rw [←quotientDomain_closed w S hS]
    exact block_mem w S hS (a i)
  have heq : (fun i => (⟨block w S (a i).val,hvalid i⟩ : c.classCodes (embedding S)))=
      (fun i => c.codeValue (embedding S) (a i)) := by
    funext i
    exact Subtype.ext (block_closed w S hS (a i))
  rw [show w (fun i => (a i).val)=(restrictedOperation hS a).val from rfl,block_closed w S hS]
  rw [operation,dif_pos hS,dif_pos hvalid]
  change (c.classOperation (embedding S) (fun i => ⟨block w S (a i).val,hvalid i⟩)).val=_
  rw [heq,c.classOperation_codeValue]
  rfl

theorem operation_mem (w : (Fin m → D) → D) (S : Finset D) (hS : IsSubuniverse w (S : Set D))
    (a : Fin m → Finset D) (ha : ∀i,a i∈quotientDomain w S) : operation w S a∈quotientDomain w S := by
  classical
  have hvalid : ∀i,a i∈(linearKernel (restrictedOperation hS)).classCodes (embedding S) := by
    simpa only [quotientDomain_closed w S hS] using ha
  rw [operation,dif_pos hS,dif_pos hvalid,quotientDomain_closed w S hS]
  exact ((linearKernel (restrictedOperation hS)).classOperation (embedding S) (fun i => ⟨a i,hvalid i⟩)).property

end ImpDichotomy.Complexity.LinearKernelCodeMachine
