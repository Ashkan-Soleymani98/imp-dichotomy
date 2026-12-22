import ImpDichotomy.Complexity.HomogeneousCircuitCoding
import ImpDichotomy.Reduction.Homogeneous.CircuitFlatGates

/-! # Input numbering preserves the actual shared circuit -/

namespace ImpDichotomy.Reduction.Homogeneous.Circuit

variable {I J V : Type} [Add V] [SMul ℚ V]

def relabelInputs (f : I → J) {n : ℕ} : Circuit I n → Circuit J n
  | .empty => .empty
  | .append C g => .append (relabelInputs f C) (g.mapRef (Sum.map f id))

theorem run_relabelInputs (f : I → J) {n : ℕ} (C : Circuit I n) (input : J → V) :
    (C.relabelInputs f).run input=C.run (input ∘ f) := by
  induction C with
  | empty => rfl
  | @append n C g ih =>
    simp only [relabelInputs,run,ih]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      rw [CircuitGate.eval_mapRef]
      congr 1
      funext r
      cases r <;> rfl
    · simp only [Fin.snoc_castSucc]

theorem output_relabelInputs (f : I → J) {n : ℕ} (C : Circuit I n) (input : J → V)
    (ref : I ⊕ Fin n) :
    (C.relabelInputs f).output (Sum.map f id ref) input=C.output ref (input ∘ f) := by
  cases ref with
  | inl i => rfl
  | inr i => exact congrFun (C.run_relabelInputs f input) i

end ImpDichotomy.Reduction.Homogeneous.Circuit

namespace ImpDichotomy.Complexity.HomogeneousCircuitMachine

def inputIndex {m : ℕ} : Unit ⊕ Fin m → Fin (m+1) := Sum.elim (fun _ => 0) Fin.succ

def inputAt {V : Type} {m : ℕ} (v : Unit ⊕ Fin m → V) : Fin (m+1) → V :=
  Fin.cons (v (.inl ())) (fun i => v (.inr i))

theorem inputAt_comp_inputIndex {V : Type} {m : ℕ} (v : Unit ⊕ Fin m → V) :
    inputAt v ∘ inputIndex=v := by
  funext ref
  cases ref with
  | inl u => cases u; simp only [Function.comp_apply,inputIndex,Sum.elim_inl,inputAt,Fin.cons_zero]
  | inr i => simp only [Function.comp_apply,inputIndex,Sum.elim_inr,inputAt,Fin.cons_succ]

theorem canonicalRows_inputAt {m w : ℕ} (v : Unit ⊕ Fin m → Fin w → ℚ) :
    canonicalRows (inputAt v)=RationalRowMachine.canonicalRow (v (.inl ()))::
      List.ofFn (fun i => RationalRowMachine.canonicalRow (v (.inr i))) := by
  simp only [canonicalRows,List.ofFn_succ,inputAt,Fin.cons_zero,Fin.cons_succ]

end ImpDichotomy.Complexity.HomogeneousCircuitMachine
