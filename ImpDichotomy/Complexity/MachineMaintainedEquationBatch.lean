import ImpDichotomy.Complexity.MaintainedSourceEquationInvariant
import ImpDichotomy.Complexity.MachineMaintainedMixedStep

/-!
# Actual batch-equation interface for independent-prefix learning

A nonlinked image may require several equations. This program appends a
literal list of sparse prime-tagged rows and regenerates every prime chart
on the unchanged original reference columns. It does not execute the linked
single-hyperplane learner, and it assumes no equation-generation oracle.
-/

namespace ImpDichotomy.Complexity.MaintainedEquationBatchMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Store := MaintainedEquationChartMachine.Input (D := D)
abbrev Input := Store (D := D)×MaintainedEquationChartMachine.Rows
def encoding := ProductMachine.encoding (MaintainedEquationChartMachine.encoding (D := D)) MaintainedEquationChartMachine.rowsEncoding
def resultEncoding := ProductMachine.encoding (MaintainedEquationChartMachine.encoding (D := D)) MaintainedEquationChartMachine.resultEncoding

def append (input : Input (D := D)) : Store (D := D) := (input.1.1++input.2,input.1.2)

noncomputable def appendComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (MaintainedEquationChartMachine.encoding (D := D)) append := by
  let er := MaintainedEquationChartMachine.rowsEncoding
  let eq := ScopedInstanceMachine.encoding (D := D)
  have hs := productFirstTotalComputableInPolyTime (MaintainedEquationChartMachine.encoding (D := D)) er
  have hold := MachineComposition.comp hs (productFirstTotalComputableInPolyTime er eq)
  have href := MachineComposition.comp hs (productSecondTotalComputableInPolyTime er eq)
  have hnew := productSecondTotalComputableInPolyTime (MaintainedEquationChartMachine.encoding (D := D)) er
  have hrows := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hold hnew)
    (FoldMachine.appendComputableInPolyTime IndexedPrimeEquationMachine.equationEncoding)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hrows href

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) :=
  (append input,MaintainedEquationChartMachine.run w hm (append input))

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (encoding (D := D)) (resultEncoding (D := D)) (run w hm) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator appendComputableInPolyTime
    (MachineComposition.comp appendComputableInPolyTime (MaintainedEquationChartMachine.computableInPolyTime w hm))

theorem reference_unchanged (input : Input (D := D)) : (append input).2=input.1.2 := rfl

theorem append_empty (store : Store (D := D)) : append (store,[])=store := by
  cases store
  simp only [append,List.append_nil]

theorem append_append (store : Store (D := D)) (first second : MaintainedEquationChartMachine.Rows) :
    append (append (store,first),second)=append (store,first++second) := by
  exact Prod.ext (List.append_assoc _ _ _) rfl

end ImpDichotomy.Complexity.MaintainedEquationBatchMachine

namespace ImpDichotomy.Complexity.MaintainedEquationChartMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

local instance batchPrimeFact (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

theorem fieldRows_append_batch (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D))
    (batch : Rows) (q : primePalette w hm) :
    fieldRows w hm (MaintainedEquationBatchMachine.append (input,batch)) q=
      fieldRows w hm input q++(batch.filter (PrimeSparseMatrixMachine.hasPrime q.val)).map
        (PrimeSparseMatrixMachine.vectorEquation q.val (ActiveLinearCoordinateMachine.columns w hm q.val input.2)) := by
  simp only [fieldRows,data,MaintainedEquationBatchMachine.append,PrimeSparseMatrixMachine.equations,List.filter_append,List.map_append]

end ImpDichotomy.Complexity.MaintainedEquationChartMachine

namespace ImpDichotomy.Complexity.MaintainedSourceEquationInvariant

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

variable (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)

local instance batchInvariantPrimeFact (q : primePalette w hm) : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩

theorem append_batch_retains (rows batch : MaintainedEquationChartMachine.Rows)
    (hrows : Retains w hm P hclosed hne raw hraw rows)
    (hbatch : ∀v∈LinearSolutionImage.realized w hm P hclosed hne raw hraw,∀q : primePalette w hm,
      ∀e∈batch,e.1=q.val → FiniteFieldColumnElimination.Holds
        (PrimeSparseMatrixMachine.vectorEquation q.val (columns w hm q.val raw) e) (v q)) :
    Retains w hm P hclosed hne raw hraw (rows++batch) := by
  intro v hv q
  change ∀r∈MaintainedEquationChartMachine.fieldRows w hm (MaintainedEquationBatchMachine.append ((rows,raw),batch)) q,_
  rw [MaintainedEquationChartMachine.fieldRows_append_batch]
  intro row hrow
  rcases List.mem_append.mp hrow with hold|hnew
  · exact hrows v hv q row hold
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hnew
    obtain ⟨he,hprime⟩ := List.mem_filter.mp he
    exact hbatch v hv q e he (of_decide_eq_true hprime)

end ImpDichotomy.Complexity.MaintainedSourceEquationInvariant
