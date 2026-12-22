import ImpDichotomy.Complexity.MachinePointwiseTime
import ImpDichotomy.Complexity.MachineFold

/-! # Pointwise execution bounds for the existing actual fold program

This is the same framed finite TM2 computer used for polynomial folds. Only
its execution theorem is generalized to a separately proved, possibly
output-sensitive, bound on the actual prefix accumulator word.
-/

namespace ImpDichotomy.Complexity.FoldMachine

open Turing Computability MachineComposition

variable {A S : Type} (ea : FinEncoding A) (es : FinEncoding S) (step : A × S → S)
variable (hf : TM2ComputableInPolyTime (ProductMachine.encoding ea es) es step)

def pointwiseCost (width : List A × S → ℕ) (pair : List A × S) : ℕ :=
  let n:=((inputEncoding ea es).encode pair).length
  pair.1.length*iterationBudget hf.time n (width pair)+1+2*(n-1)+4

noncomputable def pointwiseComputerOutputs (default : es.Γ) (width : List A × S → ℕ)
    (hsize : ∀ (xs : List A) (s : S) before after,xs=before++after →
      (es.encode (fold step before s)).length≤width (xs,s)) (pair : List A × S) :
    letI := ea.ΓFin
    letI := es.ΓFin
    TM2OutputsInTime (computer hf.tm hf.inputAlphabet hf.outputAlphabet default)
      ((inputEncoding ea es).encode pair) (some (es.encode (fold step pair.1 pair.2)))
      (pointwiseCost ea es step hf width pair) := by
  letI := ea.ΓFin
  letI := es.ΓFin
  let n:=((inputEncoding ea es).encode pair).length
  have hn : n=(encodeList ea pair.1).length+(es.encode pair.2).length+1 :=
    ProductMachine.encoding_length _ _ _
  have hitems : ∀a∈pair.1,(ea.encode a).length≤n := by
    intro a ha
    have h := item_length_le_encodeList_length ea pair.1 a ha
    omega
  have hi := initialize_run hf.tm hf.inputAlphabet hf.outputAlphabet default
    (encodeList ea pair.1) (es.encode pair.2)
  have hl := bounded_loop_run ea es step hf default pair.1 pair.2 n (width pair) hitems
    (hsize pair.1 pair.2)
  have h := EvalsToInTime.trans (computer hf.tm hf.inputAlphabet hf.outputAlphabet default).step
    _ _ _ _ _ hi hl
  refine ⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩
  dsimp only [pointwiseCost]
  change pair.1.length*iterationBudget hf.time n (width pair)+1+
    (2*((encodeList ea pair.1).length+(es.encode pair.2).length)+4)≤
      pair.1.length*iterationBudget hf.time n (width pair)+1+2*(n-1)+4
  omega

noncomputable def pointwiseComputable (default : es.Γ) (width : List A × S → ℕ)
    (hsize : ∀ (xs : List A) (s : S) before after,xs=before++after →
      (es.encode (fold step before s)).length≤width (xs,s)) :
    TM2ComputableWithin (inputEncoding ea es) es (fun pair => fold step pair.1 pair.2)
      (pointwiseCost ea es step hf width) := by
  letI := ea.ΓFin
  letI := es.ΓFin
  refine {
    tm := computer hf.tm hf.inputAlphabet hf.outputAlphabet default
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    outputsFun := ?_ }
  intro pair
  change TM2OutputsInTime (computer hf.tm hf.inputAlphabet hf.outputAlphabet default)
    (((inputEncoding ea es).encode pair).map id) (some ((es.encode (fold step pair.1 pair.2)).map id)) _
  simp only [List.map_id]
  exact pointwiseComputerOutputs ea es step hf default width hsize pair

noncomputable def pointwiseTimePolynomial : Polynomial ℕ :=
  (Polynomial.X+1)*(hf.time.comp (2*Polynomial.X+1)+20*(2*Polynomial.X+1))+10*(Polynomial.X+1)

theorem pointwiseCost_le (width : List A × S → ℕ) (pair : List A × S) (N : ℕ)
    (hn : ((inputEncoding ea es).encode pair).length≤N) (hw : width pair≤N) :
    pointwiseCost ea es step hf width pair≤(pointwiseTimePolynomial ea es step hf).eval N := by
  let n:=((inputEncoding ea es).encode pair).length
  change n≤N at hn
  have hc : pair.1.length≤n := by
    have hl := length_le_encodeList_length ea pair.1
    have he:=ProductMachine.encoding_length (listEncoding ea) es pair
    change n=(encodeList ea pair.1).length+(es.encode pair.2).length+1 at he
    omega
  have htime := SerialProgram.natPolynomial_eval_monotone hf.time
    (by omega : n+width pair+1≤2*N+1)
  change hf.time.eval (n+width pair+1)≤hf.time.eval (2*N+1) at htime
  have hib : iterationBudget hf.time n (width pair)≤hf.time.eval (2*N+1)+20*(2*N+1) := by
    unfold iterationBudget
    omega
  have hm := Nat.mul_le_mul (hc.trans hn) hib
  simp only [pointwiseTimePolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X]
  dsimp only [pointwiseCost]
  change pair.1.length*iterationBudget hf.time n (width pair)+1+2*(n-1)+4≤_
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-- A mathematical size measure of the finitely many actual prefix values;
no execution time or simulator occurs in this definition. -/
def dataPrefixWidth (pair : List A × S) : ℕ :=
  ((List.range (pair.1.length+1)).map (fun k => (es.encode (fold step (pair.1.take k) pair.2)).length)).sum

theorem dataPrefixWidth_bound (xs : List A) (s : S) (before after : List A) (h : xs=before++after) :
    (es.encode (fold step before s)).length≤dataPrefixWidth es step (xs,s) := by
  apply List.single_le_sum (fun _ _ => Nat.zero_le _)
  apply List.mem_map.mpr
  refine ⟨before.length,List.mem_range.mpr (by rw [h,List.length_append]; omega),?_⟩
  rw [h,List.take_append_of_le_length (by rfl),List.take_length]

theorem dataPrefixWidth_le (pair : List A × S) (N : ℕ)
    (h : ∀k≤pair.1.length,(es.encode (fold step (pair.1.take k) pair.2)).length≤N) :
    dataPrefixWidth es step pair≤(pair.1.length+1)*N := by
  unfold dataPrefixWidth
  calc
    _ ≤ ((List.range (pair.1.length+1)).map (fun _ => N)).sum := by
      apply List.sum_le_sum
      intro k hk
      exact h k (by have hk:=List.mem_range.mp hk; omega)
    _ = _ := by simp

end ImpDichotomy.Complexity.FoldMachine
