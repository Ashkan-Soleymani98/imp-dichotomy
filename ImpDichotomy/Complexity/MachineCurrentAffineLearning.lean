import ImpDichotomy.Complexity.MachineFiniteFieldAffineMap
import ImpDichotomy.Complexity.AffineLearningRawCorrectness
import ImpDichotomy.Complexity.AffineEquationStepBounds

/-! # Actual learning through maintained affine coordinates

Fresh parameters are evaluated in the supplied current affine map before
calling the original total Boolean program. The returned learned equation is
then transported to the old ambient coordinates by the real dual solver.
This keeps coordinate changes explicit and stack held.
-/

namespace ImpDichotomy.Complexity.CurrentAffineLearningMachine

open Turing Computability MachineComposition FiniteFieldRowMachine

variable {F C : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev AffineData := FiniteFieldAffineMapMachine.AffineData (F := F)
abbrev vectorEncoding := coefficientsEncoding (F := F)
abbrev affineEncoding := FiniteFieldAffineMapMachine.affineEncoding (F := F)
def contextEncoding (ec : FinEncoding C) := ProductMachine.encoding (affineEncoding (F := F)) ec
def queryEncoding (ec : FinEncoding C) := ProductMachine.encoding (vectorEncoding (F := F)) (contextEncoding (F := F) ec)

def query (input : List F × (AffineData (F := F) × C)) : List F × C :=
  (FiniteFieldAffineMapMachine.apply (input.1,input.2.1),input.2.2)

noncomputable def queryComputableInPolyTime (ec : FinEncoding C) :
    TM2ComputableInPolyTime (queryEncoding (F := F) ec) (AnchoredAffineLearningMachine.inputEncoding (F := F) ec) query := by
  have hz:=productFirstTotalComputableInPolyTime (vectorEncoding (F := F)) (contextEncoding (F := F) ec)
  have hc:=productSecondTotalComputableInPolyTime (vectorEncoding (F := F)) (contextEncoding (F := F) ec)
  have ha:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime (affineEncoding (F := F)) ec)
  have hx:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime (affineEncoding (F := F)) ec)
  have hv:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz ha) FiniteFieldAffineMapMachine.computableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hx

def oracle (original : List F × C → Bool) (input : List F × (AffineData (F := F) × C)) : Bool := original (query input)

noncomputable def oracleComputableInPolyTime (ec : FinEncoding C) (original : List F × C → Bool)
    (htime : TM2ComputableInPolyTime (AnchoredAffineLearningMachine.inputEncoding (F := F) ec) finEncodingBoolBool original) :
    TM2ComputableInPolyTime (queryEncoding (F := F) ec) finEncodingBoolBool (oracle original) :=
  MachineComposition.comp (queryComputableInPolyTime ec) htime

def declarations (context : AffineData (F := F) × C) : List Unit := context.1.2.map (fun _ => ())

noncomputable def declarationsComputableInPolyTime (ec : FinEncoding C) :
    TM2ComputableInPolyTime (contextEncoding (F := F) ec) UnitVectorMachine.columnsEncoding declarations := by
  have ha:=productFirstTotalComputableInPolyTime (affineEncoding (F := F)) ec
  have hb:=MachineComposition.comp ha (productSecondTotalComputableInPolyTime (vectorEncoding (F := F)) (FiniteFieldBasisMachine.basisEncoding (F := F)))
  exact MachineComposition.comp hb (encodedListMapComputableInPolyTime (FiniteFieldBasisMachine.directionEncoding (F := F))
    (singletonEncoding Unit) (fun _ : ℕ × List F => ())
    (constantEncodedComputableInPolyTime (FiniteFieldBasisMachine.directionEncoding (F := F)) (singletonEncoding Unit) ()))

def learned (alphabet : List F) (original : List F × C → Bool) (context : AffineData (F := F) × C) : List F × (List F × F) :=
  AffineLearningMachine.fullEquation alphabet (oracle original) (declarations context,context)

noncomputable def learnedComputableInPolyTime (ec : FinEncoding C) (alphabet : List F) (original : List F × C → Bool)
    (htime : TM2ComputableInPolyTime (AnchoredAffineLearningMachine.inputEncoding (F := F) ec) finEncodingBoolBool original) :
    TM2ComputableInPolyTime (contextEncoding (F := F) ec) (AnchoredAffineLearningMachine.equationEncoding (F := F)) (learned alphabet original) := by
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator (declarationsComputableInPolyTime ec)
    (idComputableInPolyTime (contextEncoding (F := F) ec)))
    (AffineLearningMachine.computableInPolyTime (contextEncoding (F := F) ec) alphabet _ (oracleComputableInPolyTime ec original htime))

def needsCut (original : List F × C → Bool) (context : AffineData (F := F) × C) : Bool :=
  (AffineLearningMachine.outside (oracle original) (declarations context,context)).1

noncomputable def needsCutComputableInPolyTime (ec : FinEncoding C) (original : List F × C → Bool)
    (htime : TM2ComputableInPolyTime (AnchoredAffineLearningMachine.inputEncoding (F := F) ec) finEncodingBoolBool original) :
    TM2ComputableInPolyTime (contextEncoding (F := F) ec) finEncodingBoolBool (needsCut original) := by
  have ho:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator (declarationsComputableInPolyTime ec)
    (idComputableInPolyTime (contextEncoding (F := F) ec)))
    (AffineLearningMachine.outsideComputableInPolyTime (contextEncoding (F := F) ec) _ (oracleComputableInPolyTime ec original htime))
  exact MachineComposition.comp ho (productFirstTotalComputableInPolyTime finEncodingBoolBool (vectorEncoding (F := F)))

def transportInput (alphabet : List F) (original : List F × C → Bool) (context : AffineData (F := F) × C) :
    AffineEquationTransportMachine.Input (F := F) :=
  (context.1.1,(context.1.2,learned alphabet original context))

noncomputable def transportInputComputableInPolyTime (ec : FinEncoding C) (alphabet : List F) (original : List F × C → Bool)
    (htime : TM2ComputableInPolyTime (AnchoredAffineLearningMachine.inputEncoding (F := F) ec) finEncodingBoolBool original) :
    TM2ComputableInPolyTime (contextEncoding (F := F) ec) (AffineEquationTransportMachine.inputEncoding (F := F)) (transportInput alphabet original) := by
  have ha:=productFirstTotalComputableInPolyTime (affineEncoding (F := F)) ec
  have hp:=MachineComposition.comp ha (productFirstTotalComputableInPolyTime (vectorEncoding (F := F)) (FiniteFieldBasisMachine.basisEncoding (F := F)))
  have hb:=MachineComposition.comp ha (productSecondTotalComputableInPolyTime (vectorEncoding (F := F)) (FiniteFieldBasisMachine.basisEncoding (F := F)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb (learnedComputableInPolyTime ec alphabet original htime))

theorem learned_target_one (alphabet : List F) (original : List F × C → Bool) (context : AffineData (F := F) × C)
    (h : needsCut original context=true) : (learned alphabet original context).2.2=1 := by
  change (AffineLearningMachine.outside (oracle original) (declarations context,context)).1=true at h
  simp [learned,AffineLearningMachine.fullEquation,h,AnchoredAffineLearningMachine.equation]

variable {n k : ℕ}

def canonicalContext (point : Fin n → F) (basis : Fin k → Fin n → F) (labels : Fin k → ℕ) (context : C) : AffineData (F := F) × C :=
  ((List.ofFn point,List.ofFn (fun i => (labels i,List.ofFn (basis i)))),context)

theorem query_ofFn (point : Fin n → F) (basis : Fin k → Fin n → F) (labels : Fin k → ℕ) (context : C) (z : Fin k → F) :
    query (List.ofFn z,canonicalContext point basis labels context)=
      (List.ofFn (AffineEquationTransport.parameterize point basis z),context) := by
  rw [query,canonicalContext,FiniteFieldAffineMapMachine.apply_ofFn]

/-- Exact source learner output after the supplied affine coordinate change. -/
theorem learned_canonical (alphabet : List F) (original : List F × C → Bool)
    (point : Fin n → F) (basis : Fin k → Fin n → F) (labels : Fin k → ℕ) (context : C) :
    learned alphabet original (canonicalContext point basis labels context)=
      AffineLearningMachine.encodeEquation
        (CSP.AffineLearning.learnEquation alphabet
          (fun z : Fin k → F => original (List.ofFn (AffineEquationTransport.parameterize point basis z),context))).1 := by
  rw [learned,show declarations (canonicalContext point basis labels context)=List.replicate k () from by
    simp only [declarations,canonicalContext,List.map_const',List.length_ofFn]]
  apply AffineLearningMachine.fullEquation_replicate
  intro z
  rw [oracle,query_ofFn]

end ImpDichotomy.Complexity.CurrentAffineLearningMachine
