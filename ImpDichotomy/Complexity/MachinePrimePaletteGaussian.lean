import ImpDichotomy.Complexity.PrimeSparseMatrixCorrectness
import ImpDichotomy.Complexity.MachineEncodedFiniteConjunction

/-! # Actual finite conjunction of prime-field Gaussian feasibility programs -/

namespace ImpDichotomy.Complexity.PrimePaletteGaussianMachine

open Turing Computability MachineComposition IndexedPrimeEquationMachine

variable (s : Finset ℕ) (hp : ∀ p∈s,p.Prime)

def block (q : s) : Output → Bool := by
  letI : Fact q.val.Prime := ⟨hp q.val q.property⟩
  exact PrimeSparseMatrixMachine.solve q.val

noncomputable def blockComputableInPolyTime (q : s) :
    TM2ComputableInPolyTime outputEncoding finEncodingBoolBool (block s hp q) := by
  letI : Fact q.val.Prime := ⟨hp q.val q.property⟩
  exact PrimeSparseMatrixMachine.solveComputableInPolyTime q.val

noncomputable def tests : List (Output → Bool) := s.attach.toList.map (block s hp)
noncomputable def run (data : Output) : Bool := EncodedFiniteConjunctionMachine.run (tests s hp) data

noncomputable def computableInPolyTime : TM2ComputableInPolyTime outputEncoding finEncodingBoolBool (run s hp) := by
  have hfs : ∀ f∈tests s hp,Nonempty (TM2ComputableInPolyTime outputEncoding finEncodingBoolBool f) := by
    intro f hf
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp hf
    exact ⟨blockComputableInPolyTime s hp q⟩
  exact EncodedFiniteConjunctionMachine.computableInPolyTime outputEncoding ProductMachine.Symbol.separator _
    (fun f hf => Classical.choice (hfs f hf))

theorem run_eq_true_iff (data : Output) : run s hp data=true ↔ ∀ q : s,block s hp q data=true := by
  rw [run,EncodedFiniteConjunctionMachine.run_eq_true_iff]
  simp only [tests,List.forall_mem_map,Finset.mem_toList,Finset.mem_attach,true_implies]

private theorem holds_at_prime (p : ℕ) [Fact p.Prime] (e : Equation) (he : e.1=p)
    (values : ∀ p : ℕ,ℕ → ZMod p) : e.Holds values ↔ PrimeSparseMatrixMachine.SparseHolds p e (values p) := by
  rcases e with ⟨q,b,terms⟩
  dsimp only at he
  subst p
  rfl

theorem correct (data : Output) (hn : data.1.Nodup)
    (hprimes : ∀ e∈data.2,e.1∈s) (hterms : ∀ e∈data.2,∀ t∈e.2.2,t.1∈data.1) :
    run s hp data=true ↔ ∃ values : ∀ p : ℕ,ℕ → ZMod p,∀ e∈data.2,e.Holds values := by
  rw [run_eq_true_iff]
  constructor
  · intro hblocks
    have hex (q : s) : ∃ values : ℕ → ZMod q.val,
        ∀ e∈data.2,e.1=q.val → @PrimeSparseMatrixMachine.SparseHolds q.val ⟨hp q.val q.property⟩ e values := by
      letI : Fact q.val.Prime := ⟨hp q.val q.property⟩
      have htest:=hblocks q
      obtain ⟨values,hvalues⟩:=(PrimeSparseMatrixMachine.solve_eq_true_iff q.val data hn
        (fun e he => hterms e (List.mem_filter.mp he).1)).mp htest
      refine ⟨values,?_⟩
      intro e he heq
      exact hvalues e (List.mem_filter.mpr ⟨he,by simpa only [PrimeSparseMatrixMachine.hasPrime,decide_eq_true_eq] using heq⟩)
    choose values hvalues using hex
    let allValues : ∀ p : ℕ,ℕ → ZMod p := fun p => if h : p∈s then values ⟨p,h⟩ else fun _ => 0
    refine ⟨allValues,?_⟩
    intro e he
    have hmem:=hprimes e he
    letI : Fact e.1.Prime := ⟨hp e.1 hmem⟩
    apply (holds_at_prime e.1 e rfl allValues).mpr
    change PrimeSparseMatrixMachine.SparseHolds e.1 e (if h : e.1∈s then values ⟨e.1,h⟩ else fun _ => 0)
    rw [dif_pos hmem]
    exact hvalues ⟨e.1,hmem⟩ e he rfl
  · rintro ⟨values,hvalues⟩ q
    letI : Fact q.val.Prime := ⟨hp q.val q.property⟩
    apply (PrimeSparseMatrixMachine.solve_eq_true_iff q.val data hn
      (fun e he => hterms e (List.mem_filter.mp he).1)).mpr
    refine ⟨values q.val,?_⟩
    intro e he
    obtain ⟨he,heq⟩:=List.mem_filter.mp he
    have hprime : e.1=q.val := by simpa only [PrimeSparseMatrixMachine.hasPrime,decide_eq_true_eq] using heq
    exact (holds_at_prime q.val e hprime values).mp (hvalues e he)

end ImpDichotomy.Complexity.PrimePaletteGaussianMachine
