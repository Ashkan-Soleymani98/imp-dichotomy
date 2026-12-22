import ImpDichotomy.Complexity.MachineLinearKernelCodes

/-! # Actual fixed finite membership lookup for the literal linear congruence -/

namespace ImpDichotomy.Complexity.LinearKernelCodeMachine

open Turing Computability Algebra CSP.AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

noncomputable def related (w : (Fin m → D) → D) (data : Finset D × (D × D)) : Bool := by
  classical
  exact decide (IsSubuniverse w (data.1 : Set D) ∧ data.2.1∈data.1 ∧ data.2.2∈data.1 ∧
    block w data.1 data.2.1=block w data.1 data.2.2)

def relatedEncoding := ProductMachine.encoding (singletonEncoding (Finset D))
  (ProductMachine.encoding (singletonEncoding D) (singletonEncoding D))

noncomputable def relatedComputableInPolyTime (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (relatedEncoding (D := D)) finEncodingBoolBool (related w) :=
  FiniteEncodedFunctionMachine.computableInPolyTime (relatedEncoding (D := D)) finEncodingBoolBool false false (related w)

theorem related_closed (w : (Fin m → D) → D) (S : Finset D) (hS : IsSubuniverse w (S : Set D))
    (a b : ↥(S : Set D)) : related w (S,(a.val,b.val))=true ↔
      (linearKernel (restrictedOperation hS)).setoid.r a b := by
  classical
  rw [related,decide_eq_true_eq]
  constructor
  · intro h
    exact (block_eq_iff w S hS a b).mp h.2.2.2
  · intro h
    exact ⟨hS,a.property,b.property,(block_eq_iff w S hS a b).mpr h⟩

noncomputable def relation (w : (Fin m → D) → D) (S : Finset D) : Finset (D × D) :=
  (S ×ˢ S).filter (fun ab => related w (S,ab))

noncomputable def relationComputableInPolyTime (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (singletonEncoding (Finset D)) (singletonEncoding (Finset (D × D))) (relation w) :=
  finiteInputFunctionComputableInPolyTime (singletonEncoding (Finset (D × D))) (∅ : Finset (D × D)) (relation w)

theorem mem_relation_closed (w : (Fin m → D) → D) (S : Finset D) (hS : IsSubuniverse w (S : Set D))
    (a b : ↥(S : Set D)) : (a.val,b.val)∈relation w S ↔ (linearKernel (restrictedOperation hS)).setoid.r a b := by
  rw [relation,Finset.mem_filter]
  have hm : (a.val,b.val)∈S ×ˢ S := Finset.mem_product.mpr ⟨a.property,b.property⟩
  exact (and_iff_right hm).trans (related_closed w S hS a b)

noncomputable def operationComputableInPolyTime (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (singletonEncoding (Finset D)) (singletonEncoding (Fin m → Finset D)))
      (singletonEncoding (Finset D)) (fun data : Finset D × (Fin m → Finset D) => operation w data.1 data.2) :=
  FiniteEncodedFunctionMachine.computableInPolyTime _ (singletonEncoding (Finset D)) (∅ : Finset D) (∅ : Finset D)
    (fun data : Finset D × (Fin m → Finset D) => operation w data.1 data.2)

end ImpDichotomy.Complexity.LinearKernelCodeMachine
