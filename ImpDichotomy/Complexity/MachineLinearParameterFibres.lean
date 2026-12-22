import ImpDichotomy.Complexity.MachineAnchoredAffineLearning
import ImpDichotomy.Complexity.MachineLinearFailedProbe

/-! # Actual prime-parameter words to literal quotient-class fibre queries

The parameter vector and every Gaussian direction stay on stacks. An indexed
scan forms the field-linear combination of the actual direction words, then
the already checked inverse dictionary and fibre writer construct the query.
All list lengths drive real scans; binary indices are used only for lookup.
-/

namespace ImpDichotomy.Complexity.LinearParameterFibreMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}
variable (p : ℕ) [Fact p.Prime]

abbrev Scalar := ZMod p
abbrev Row := ℕ × List ℕ
def rowEncoding := ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.natListEncoding
def rowsEncoding := FoldMachine.listEncoding rowEncoding
def vectorEncoding := FoldMachine.listEncoding (singletonEncoding (Scalar p))
def inputEncoding := ProductMachine.encoding (vectorEncoding p) (ScopedInstanceMachine.encoding (D := D))
def sumContextEncoding := ProductMachine.encoding finEncodingNatBool (vectorEncoding p)
def contributionInputEncoding := ProductMachine.encoding rowEncoding
  (ProductMachine.encoding finEncodingNatBool (sumContextEncoding p))

def contribution (input : Row × (ℕ × (ℕ × List (Scalar p)))) : Scalar p :=
  input.2.2.2[input.2.1]?.getD 0*(input.1.2[input.2.2.1]?.getD 0 : ℕ)

noncomputable def contributionComputableInPolyTime :
    TM2ComputableInPolyTime (contributionInputEncoding p) (singletonEncoding (Scalar p)) (contribution p) := by
  have hr:=productFirstTotalComputableInPolyTime rowEncoding (ProductMachine.encoding finEncodingNatBool (sumContextEncoding p))
  have hx:=productSecondTotalComputableInPolyTime rowEncoding (ProductMachine.encoding finEncodingNatBool (sumContextEncoding p))
  have hi:=MachineComposition.comp hx (productFirstTotalComputableInPolyTime finEncodingNatBool (sumContextEncoding p))
  have hc:=MachineComposition.comp hx (productSecondTotalComputableInPolyTime finEncodingNatBool (sumContextEncoding p))
  have hj:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool (vectorEncoding p))
  have hv:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool (vectorEncoding p))
  have hword:=MachineComposition.comp hr (productSecondTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding)
  have ha:=MachineComposition.comp (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hi)
    (ListIndexMachine.computableInPolyTime (singletonEncoding (Scalar p))))
    (optionGetDComputableInPolyTime (singletonEncoding (Scalar p)) (0 : Scalar p))
  have hbNat:=MachineComposition.comp (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hword hj)
    (ListIndexMachine.computableInPolyTime finEncodingNatBool)) (optionGetDComputableInPolyTime finEncodingNatBool 0)
  have hb:=MachineComposition.comp hbNat (NatPrimeResidueMachine.computableInPolyTime p)
  have hmul:=FiniteEncodedFunctionMachine.computableInPolyTime
    (ProductMachine.encoding (singletonEncoding (Scalar p)) (singletonEncoding (Scalar p)))
    (singletonEncoding (Scalar p)) (0 : Scalar p) 0 (fun pair : Scalar p × Scalar p => pair.1*pair.2)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hb) hmul

def sumInputEncoding := ProductMachine.encoding rowsEncoding (sumContextEncoding p)
def combination (input : List Row × (ℕ × List (Scalar p))) : Scalar p :=
  (IndexedContextMapMachine.mapFrom (contribution p) input.2 0 input.1).sum

noncomputable def combinationComputableInPolyTime :
    TM2ComputableInPolyTime (sumInputEncoding p) (singletonEncoding (Scalar p)) (combination p) := by
  exact MachineComposition.comp (IndexedContextMapMachine.computableInPolyTime rowEncoding (singletonEncoding (Scalar p))
    (sumContextEncoding p) (contribution p) (contributionComputableInPolyTime p)) FiniteFieldRowMachine.sumComputableInPolyTime

def wordContextEncoding := ProductMachine.encoding rowsEncoding (vectorEncoding p)
def wordEntryInputEncoding := ProductMachine.encoding finEncodingNatBool
  (ProductMachine.encoding finEncodingNatBool (wordContextEncoding p))

def wordEntry (input : ℕ × (ℕ × (List Row × List (Scalar p)))) : ℕ :=
  (combination p (input.2.2.1,(input.2.1,input.2.2.2))).val

noncomputable def wordEntryComputableInPolyTime :
    TM2ComputableInPolyTime (wordEntryInputEncoding p) finEncodingNatBool (wordEntry p) := by
  have hx:=productSecondTotalComputableInPolyTime finEncodingNatBool (ProductMachine.encoding finEncodingNatBool (wordContextEncoding p))
  have hi:=MachineComposition.comp hx (productFirstTotalComputableInPolyTime finEncodingNatBool (wordContextEncoding p))
  have hc:=MachineComposition.comp hx (productSecondTotalComputableInPolyTime finEncodingNatBool (wordContextEncoding p))
  have hr:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime rowsEncoding (vectorEncoding p))
  have hv:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime rowsEncoding (vectorEncoding p))
  have hs:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hv)) (combinationComputableInPolyTime p)
  exact MachineComposition.comp hs (finiteInputFunctionComputableInPolyTime finEncodingNatBool false (fun a : Scalar p => a.val))

noncomputable def directions (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : List Row :=
  (ActiveLinearAffineOutputMachine.output w hm R p raw).2.2

noncomputable def directionsComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) rowsEncoding (directions p w hm R) := by
  exact MachineComposition.comp (MachineComposition.comp (ActiveLinearAffineOutputMachine.computableInPolyTime w hm R p)
    (productSecondTotalComputableInPolyTime finEncodingNatBool PrimeAffineOutputMachine.naturalOutputEncoding))
    (productSecondTotalComputableInPolyTime (ProductMachine.encoding finEncodingBoolBool UnboundedParserMachine.natListEncoding) rowsEncoding)

noncomputable def word (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : List (Scalar p) × ScopedInstanceMachine.Data (D := D)) : List ℕ :=
  IndexedContextMapMachine.mapFrom (wordEntry p) (directions p w hm R input.2,input.1) 0
    (ActiveLinearCoordinateMachine.columns w hm p input.2)

noncomputable def wordComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) UnboundedParserMachine.natListEncoding (word p w hm R) := by
  have hv:=productFirstTotalComputableInPolyTime (vectorEncoding p) (ScopedInstanceMachine.encoding (D := D))
  have hr:=productSecondTotalComputableInPolyTime (vectorEncoding p) (ScopedInstanceMachine.encoding (D := D))
  have hcols:=MachineComposition.comp hr (ActiveLinearCoordinateMachine.columnsComputableInPolyTime w hm p)
  have hdirs:=MachineComposition.comp hr (directionsComputableInPolyTime p w hm R)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcols
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdirs hv))
    (IndexedContextMapMachine.computableInPolyTime finEncodingNatBool finEncodingNatBool (wordContextEncoding p)
      (wordEntry p) (wordEntryComputableInPolyTime p))

noncomputable def probe (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : List (Scalar p) × ScopedInstanceMachine.Data (D := D)) : LinearAffineProbeMachine.Probe :=
  (true,(p,word p w hm R input))

noncomputable def probeComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) LinearAffineProbeMachine.probeEncoding (probe p w hm R) := by
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (constantEncodedComputableInPolyTime (inputEncoding (D := D) p) finEncodingBoolBool true)
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator
      (constantEncodedComputableInPolyTime (inputEncoding (D := D) p) finEncodingNatBool p) (wordComputableInPolyTime p w hm R))

noncomputable def fibre (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : List (Scalar p) × ScopedInstanceMachine.Data (D := D)) : ScopedInstanceMachine.Data (D := D) :=
  LinearProbeAssignmentMachine.fibre w hm R (probe p w hm R input,input.2)

noncomputable def fibreComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) (ScopedInstanceMachine.encoding (D := D)) (fibre p w hm R) := by
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator (probeComputableInPolyTime p w hm R)
    (productSecondTotalComputableInPolyTime (vectorEncoding p) (ScopedInstanceMachine.encoding (D := D))))
    (LinearProbeAssignmentMachine.fibreComputableInPolyTime w hm R)

noncomputable def test (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (input : List (Scalar p) × ScopedInstanceMachine.Data (D := D)) : Bool := solve (fibre p w hm R input)

noncomputable def testComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) finEncodingBoolBool (test p w hm R solve) :=
  MachineComposition.comp (fibreComputableInPolyTime p w hm R) hsolve

noncomputable def learn (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (alphabet : List (Scalar p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (input : List (Scalar p) × ScopedInstanceMachine.Data (D := D)) : List (Scalar p) × (List (Scalar p) × Scalar p) :=
  AnchoredAffineLearningMachine.equation alphabet (test p w hm R solve) input

noncomputable def learnComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (alphabet : List (Scalar p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (inputEncoding (D := D) p) (AnchoredAffineLearningMachine.equationEncoding (F := Scalar p))
      (learn p w hm R alphabet solve) :=
  AnchoredAffineLearningMachine.computableInPolyTime (ScopedInstanceMachine.encoding (D := D)) alphabet _
    (testComputableInPolyTime p w hm R solve hsolve)

theorem test_correct_of_smaller (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (parameters : List (Scalar p)) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    test p w hm R solve (parameters,raw)=true ↔ ∃ ψ∈P.Solutions,∀ x,
      LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=assignmentFromValues w hm P hclosed hne
        (LinearProbeAssignmentMachine.values w hm R (probe p w hm R (parameters,raw),raw)) x := by
  exact LinearProbeAssignmentMachine.test_correct_of_smaller w hm hw P hclosed hne hbound htables hmax hproper
    raw hraw (probe p w hm R (parameters,raw)) solve hIH

end ImpDichotomy.Complexity.LinearParameterFibreMachine
