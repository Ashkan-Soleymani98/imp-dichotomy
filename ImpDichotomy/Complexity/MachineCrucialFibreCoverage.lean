import ImpDichotomy.Complexity.MachineLinearFibre
import ImpDichotomy.Complexity.MachineFindFirst
import ImpDichotomy.Complexity.MachineContextBooleanScans

/-!
# Actual coverage tests at a fixed displayed list of class probes

The named classes are input stack data and remain unchanged as query
constraints change. Every recursive call is the literal class-fibre
writer. This module does not assert that arbitrary supplied probe words
describe a valid affine chart; the semantic chart contract is separate.
-/

namespace ImpDichotomy.Complexity.CrucialFibreCoverageMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Probe := LinearFibreMachine.Named (D := D)
def probeEncoding := LinearFibreMachine.namedEncoding (D := D)
def probesEncoding := FoldMachine.listEncoding (probeEncoding (D := D))
def testEncoding := ProductMachine.encoding (probeEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D))
def encoding := ProductMachine.encoding (probesEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D))

def test (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : Probe (D := D)×ScopedInstanceMachine.Data (D := D)) : Bool :=
  solve (LinearFibreMachine.fibre (input.2,input.1))

noncomputable def testComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (testEncoding (D := D)) finEncodingBoolBool (test solve) :=
  MachineComposition.comp (MachineComposition.comp
    (productSwapComputableInPolyTime (probeEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D)))
    LinearFibreMachine.computableInPolyTime) hsolve

def full (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : List (Probe (D := D))×ScopedInstanceMachine.Data (D := D)) : Bool :=
  input.1.all (fun probe => test solve (probe,input.2))

noncomputable def computableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool (full solve) :=
  ContextBooleanScanMachine.allComputableInPolyTime (probeEncoding (D := D))
    (ScopedInstanceMachine.encoding (D := D)) (test solve) (testComputableInPolyTime solve hsolve)

theorem full_eq_true (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : List (Probe (D := D))×ScopedInstanceMachine.Data (D := D)) :
    full solve input=true ↔ ∀probe∈input.1,solve (LinearFibreMachine.fibre (input.2,probe))=true := by
  simp only [full,List.all_eq_true,test]

def badCandidate (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : Probe (D := D)×ScopedInstanceMachine.Data (D := D)) : Bool×Probe (D := D) :=
  (!test solve input,input.1)

def outsideEncoding := ProductMachine.encoding finEncodingBoolBool (probeEncoding (D := D))

noncomputable def badCandidateComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (testEncoding (D := D)) (outsideEncoding (D := D)) (badCandidate solve) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (MachineComposition.comp (testComputableInPolyTime solve hsolve) booleanNotComputableInPolyTime)
    (productFirstTotalComputableInPolyTime (probeEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D)))

def outside (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : List (Probe (D := D))×ScopedInstanceMachine.Data (D := D)) : Bool×Probe (D := D) :=
  (FindFirstMachine.select Prod.fst (false,[])
    (input.1.map (fun probe => badCandidate solve (probe,input.2)))).2

noncomputable def outsideComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D)) (outsideEncoding (D := D)) (outside solve) := by
  let ep := probeEncoding (D := D)
  let eo := outsideEncoding (D := D)
  have hm := encodedListMapWithContextComputableInPolyTime ep eo (ScopedInstanceMachine.encoding (D := D))
    (badCandidate solve) (badCandidateComputableInPolyTime solve hsolve)
  have hf := MachineComposition.comp hm (FindFirstMachine.computableInPolyTime eo (false,[]) Prod.fst
    (productFirstTotalComputableInPolyTime finEncodingBoolBool ep))
  exact MachineComposition.comp hf (productSecondTotalComputableInPolyTime finEncodingBoolBool eo)

theorem outside_spec (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (probes : List (Probe (D := D))) (query : ScopedInstanceMachine.Data (D := D))
    (h : full solve (probes,query)=false) :
    (outside solve (probes,query)).1=true ∧ (outside solve (probes,query)).2∈probes ∧
      solve (LinearFibreMachine.fibre (query,(outside solve (probes,query)).2))=false := by
  induction probes with
  | nil => simp only [full,List.all_nil,Bool.true_eq_false] at h
  | cons probe probes ih =>
    cases ht : test solve (probe,query)
    · simp only [outside,List.map_cons,FindFirstMachine.select,badCandidate,ht,Bool.not_false,if_true]
      exact ⟨trivial,List.mem_cons_self,ht⟩
    · have htail : full solve (probes,query)=false := by
        simpa only [full,List.all_cons,ht,Bool.true_and] using h
      obtain ⟨hf,hm,hbad⟩ := ih htail
      simp only [outside,List.map_cons,FindFirstMachine.select,badCandidate,ht,Bool.not_true,Bool.false_eq_true,if_false]
      exact ⟨hf,List.mem_cons_of_mem probe hm,hbad⟩

end ImpDichotomy.Complexity.CrucialFibreCoverageMachine
