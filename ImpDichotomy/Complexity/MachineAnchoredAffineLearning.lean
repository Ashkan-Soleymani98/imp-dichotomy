import ImpDichotomy.Complexity.MachineContextFilter
import ImpDichotomy.Complexity.MachineListUpdate
import ImpDichotomy.Complexity.MachineFiniteEncodedFunction
import ImpDichotomy.Complexity.MachineFindFirst
import ImpDichotomy.CSP.PrimeAffineLearning

/-! # Actual coordinate-perturbation learning from an outside anchor

The queried Boolean function is supplied by a genuine total polynomial-time
TM2 certificate. The variable-length anchor and context stay on stacks.
Each coordinate filters a fixed finite alphabet before querying, scans the
actual resulting candidates, and writes the reciprocal correction. This
is the literal `equationFromOutside` function, including missing corrections.
-/

namespace ImpDichotomy.Complexity.AnchoredAffineLearningMachine

open Turing Computability MachineComposition

variable {F C : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev scalarEncoding := singletonEncoding F
abbrev vectorEncoding := FoldMachine.listEncoding (scalarEncoding (F := F))
def inputEncoding (ec : FinEncoding C) := ProductMachine.encoding (vectorEncoding (F := F)) ec
def coordinateEncoding (ec : FinEncoding C) := ProductMachine.encoding finEncodingNatBool (inputEncoding (F := F) ec)
def candidateInputEncoding (ec : FinEncoding C) := ProductMachine.encoding (scalarEncoding (F := F)) (coordinateEncoding (F := F) ec)
def selectionEncoding := ProductMachine.encoding finEncodingBoolBool (scalarEncoding (F := F))
def equationEncoding := ProductMachine.encoding (vectorEncoding (F := F))
  (ProductMachine.encoding (vectorEncoding (F := F)) (scalarEncoding (F := F)))

def old (input : ℕ × (List F × C)) : F := input.2.1[input.1]?.getD 0

noncomputable def oldComputableInPolyTime (ec : FinEncoding C) :
    TM2ComputableInPolyTime (coordinateEncoding (F := F) ec) (scalarEncoding (F := F)) old := by
  have hi:=productFirstTotalComputableInPolyTime finEncodingNatBool (inputEncoding (F := F) ec)
  have hc:=productSecondTotalComputableInPolyTime finEncodingNatBool (inputEncoding (F := F) ec)
  have ha:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime (vectorEncoding (F := F)) ec)
  exact MachineComposition.comp (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hi)
    (ListIndexMachine.computableInPolyTime (scalarEncoding (F := F))))
    (optionGetDComputableInPolyTime (scalarEncoding (F := F)) (0 : F))

def allowed (pair : F × F) : Bool := decide (pair.1≠pair.2)

noncomputable def alphabetComputableInPolyTime (ec : FinEncoding C) (alphabet : List F) :
    TM2ComputableInPolyTime (coordinateEncoding (F := F) ec) (vectorEncoding (F := F))
      (fun input => alphabet.filter (fun a => decide (a≠old input))) := by
  have hf:=FiniteEncodedFunctionMachine.computableInPolyTime
    (ProductMachine.encoding (scalarEncoding (F := F)) (scalarEncoding (F := F))) finEncodingBoolBool false false allowed
  have hlist:=constantEncodedComputableInPolyTime (coordinateEncoding (F := F) ec) (vectorEncoding (F := F)) alphabet
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hlist (oldComputableInPolyTime ec))
    (ContextFilterMachine.computableInPolyTime (scalarEncoding (F := F)) (scalarEncoding (F := F)) allowed hf)

def query (input : F × (ℕ × (List F × C))) : List F × C :=
  (ListUpdateMachine.update (input.2.2.1,(input.2.1,input.1)),input.2.2.2)

noncomputable def queryComputableInPolyTime (ec : FinEncoding C) :
    TM2ComputableInPolyTime (candidateInputEncoding (F := F) ec) (inputEncoding (F := F) ec) query := by
  have hv:=productFirstTotalComputableInPolyTime (scalarEncoding (F := F)) (coordinateEncoding (F := F) ec)
  have hp:=productSecondTotalComputableInPolyTime (scalarEncoding (F := F)) (coordinateEncoding (F := F) ec)
  have hi:=MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingNatBool (inputEncoding (F := F) ec))
  have hc:=MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingNatBool (inputEncoding (F := F) ec))
  have ha:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime (vectorEncoding (F := F)) ec)
  have hx:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime (vectorEncoding (F := F)) ec)
  have hm:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hv))
    (ListUpdateMachine.computableInPolyTime (scalarEncoding (F := F)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hx

def candidate (oracle : List F × C → Bool) (input : F × (ℕ × (List F × C))) : Bool × F :=
  (oracle (query input),input.1)

noncomputable def candidateComputableInPolyTime (ec : FinEncoding C) (oracle : List F × C → Bool)
    (htime : TM2ComputableInPolyTime (inputEncoding (F := F) ec) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (candidateInputEncoding (F := F) ec) (selectionEncoding (F := F)) (candidate oracle) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (MachineComposition.comp (queryComputableInPolyTime ec) htime)
    (productFirstTotalComputableInPolyTime (scalarEncoding (F := F)) (coordinateEncoding (F := F) ec))

def candidates (alphabet : List F) (oracle : List F × C → Bool) (input : ℕ × (List F × C)) : List (Bool × F) :=
  (alphabet.filter (fun a => decide (a≠old input))).map (fun a => candidate oracle (a,input))

noncomputable def candidatesComputableInPolyTime (ec : FinEncoding C) (alphabet : List F) (oracle : List F × C → Bool)
    (htime : TM2ComputableInPolyTime (inputEncoding (F := F) ec) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (coordinateEncoding (F := F) ec)
      (FoldMachine.listEncoding (selectionEncoding (F := F))) (candidates alphabet oracle) := by
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator (alphabetComputableInPolyTime ec alphabet)
    (idComputableInPolyTime (coordinateEncoding (F := F) ec)))
    (encodedListMapWithContextComputableInPolyTime (scalarEncoding (F := F)) (selectionEncoding (F := F))
      (coordinateEncoding (F := F) ec) (candidate oracle) (candidateComputableInPolyTime ec oracle htime))

def corrected (pair : (Bool × (Bool × F)) × F) : F := if pair.1.1 then (pair.1.2.2-pair.2)⁻¹ else 0

def coefficient (alphabet : List F) (oracle : List F × C → Bool) (input : ℕ × (List F × C)) : F :=
  corrected (FindFirstMachine.select Prod.fst (false,0) (candidates alphabet oracle input),old input)

noncomputable def coefficientComputableInPolyTime (ec : FinEncoding C) (alphabet : List F) (oracle : List F × C → Bool)
    (htime : TM2ComputableInPolyTime (inputEncoding (F := F) ec) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (coordinateEncoding (F := F) ec) (scalarEncoding (F := F)) (coefficient alphabet oracle) := by
  have hs:=MachineComposition.comp (candidatesComputableInPolyTime ec alphabet oracle htime)
    (FindFirstMachine.computableInPolyTime (selectionEncoding (F := F)) (false,0) Prod.fst
      (productFirstTotalComputableInPolyTime finEncodingBoolBool (scalarEncoding (F := F))))
  have hfinite:=FiniteEncodedFunctionMachine.computableInPolyTime
    (ProductMachine.encoding (FindFirstMachine.resultEncoding (selectionEncoding (F := F))) (scalarEncoding (F := F))) (scalarEncoding (F := F)) (0 : F) 0 corrected
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs (oldComputableInPolyTime ec)) hfinite

def coefficientEntry (alphabet : List F) (oracle : List F × C → Bool)
    (input : F × (ℕ × (List F × C))) : F := coefficient alphabet oracle input.2

def coefficients (alphabet : List F) (oracle : List F × C → Bool) (input : List F × C) : List F :=
  IndexedContextMapMachine.mapFrom (coefficientEntry alphabet oracle) input 0 input.1

noncomputable def coefficientsComputableInPolyTime (ec : FinEncoding C) (alphabet : List F) (oracle : List F × C → Bool)
    (htime : TM2ComputableInPolyTime (inputEncoding (F := F) ec) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (inputEncoding (F := F) ec) (vectorEncoding (F := F)) (coefficients alphabet oracle) := by
  have he:=MachineComposition.comp
    (productSecondTotalComputableInPolyTime (scalarEncoding (F := F)) (coordinateEncoding (F := F) ec))
    (coefficientComputableInPolyTime ec alphabet oracle htime)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productFirstTotalComputableInPolyTime (vectorEncoding (F := F)) ec) (idComputableInPolyTime (inputEncoding (F := F) ec)))
    (IndexedContextMapMachine.computableInPolyTime (scalarEncoding (F := F)) (scalarEncoding (F := F))
      (inputEncoding (F := F) ec) (coefficientEntry alphabet oracle) he)

def equation (alphabet : List F) (oracle : List F × C → Bool) (input : List F × C) : List F × (List F × F) :=
  (input.1,(coefficients alphabet oracle input,1))

noncomputable def computableInPolyTime (ec : FinEncoding C) (alphabet : List F) (oracle : List F × C → Bool)
    (htime : TM2ComputableInPolyTime (inputEncoding (F := F) ec) finEncodingBoolBool oracle) :
    TM2ComputableInPolyTime (inputEncoding (F := F) ec) (equationEncoding (F := F)) (equation alphabet oracle) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productFirstTotalComputableInPolyTime (vectorEncoding (F := F)) ec)
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator (coefficientsComputableInPolyTime ec alphabet oracle htime)
      (constantEncodedComputableInPolyTime (inputEncoding (F := F) ec) (scalarEncoding (F := F)) (1 : F)))

variable {n : ℕ}

theorem corrected_select_map (predicate : F → Bool) (alphabet : List F) (oldValue : F) :
    corrected (FindFirstMachine.select Prod.fst (false,0) (alphabet.map (fun a => (predicate a,a))),oldValue)=
      match alphabet.find? predicate with | none => 0 | some a => (a-oldValue)⁻¹ := by
  induction alphabet with
  | nil => rfl
  | cons a alphabet ih =>
    by_cases ha : predicate a=true
    · simp only [List.map_cons,FindFirstMachine.select,ha,if_true,List.find?_cons,corrected]
    · simpa only [List.map_cons,FindFirstMachine.select,ha,if_neg,List.find?_cons] using ih

theorem coefficient_ofFn (alphabet : List F) (oracle : List F × C → Bool) (context : C)
    (o : (Fin n → F) → Bool) (ho : ∀ v,oracle (List.ofFn v,context)=o v)
    (t : Fin n → F) (i : Fin n) :
    coefficient alphabet oracle (i.val,(List.ofFn t,context))=CSP.AffineLearning.learnedCoefficient alphabet o t i := by
  have hold : old (i.val,(List.ofFn t,context))=t i := by
    simp only [old,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
  have hquery (a : F) : candidate oracle (a,(i.val,(List.ofFn t,context)))=(o (Function.update t i a),a) := by
    rw [candidate,query,ListUpdateMachine.update_ofFn_fin,ho]
  rw [coefficient,candidates,hold]
  have hmap : (fun a => candidate oracle (a,(i.val,(List.ofFn t,context))))=
      (fun a => (o (Function.update t i a),a)):=funext hquery
  rw [hmap,corrected_select_map]
  rfl

theorem coefficients_ofFn (alphabet : List F) (oracle : List F × C → Bool) (context : C)
    (o : (Fin n → F) → Bool) (ho : ∀ v,oracle (List.ofFn v,context)=o v) (t : Fin n → F) :
    coefficients alphabet oracle (List.ofFn t,context)=List.ofFn (CSP.AffineLearning.learnedCoefficient alphabet o t) := by
  rw [coefficients,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext i
  simpa only [coefficientEntry,Nat.zero_add] using coefficient_ofFn alphabet oracle context o ho t i

def decodeEquation (n : ℕ) (data : List F × (List F × F)) : CSP.AffineLearning.AnchoredEquation F n :=
  ⟨fun i => data.1[i.val]?.getD 0,fun i => data.2.1[i.val]?.getD 0,data.2.2⟩

theorem decode_equation_ofFn (alphabet : List F) (oracle : List F × C → Bool) (context : C)
    (o : (Fin n → F) → Bool) (ho : ∀ v,oracle (List.ofFn v,context)=o v) (t : Fin n → F) :
    decodeEquation n (equation alphabet oracle (List.ofFn t,context))=CSP.AffineLearning.equationFromOutside alphabet o t := by
  rw [equation,coefficients_ofFn alphabet oracle context o ho t]
  simp only [decodeEquation,List.getElem?_ofFn,Fin.is_lt,dif_pos,Option.getD_some]
  rfl

theorem equation_correct (alphabet : List F) (complete : ∀ a,a∈alphabet)
    (oracle : List F × C → Bool) (context : C) (o : (Fin n → F) → Bool)
    (ho : ∀ v,oracle (List.ofFn v,context)=o v) (c : Fin n → F) (b : F)
    (horacle : ∀ v,o v=true ↔ CSP.AffineLearning.linearValue c v=b)
    (t : Fin n → F) (houtside : CSP.AffineLearning.linearValue c t≠b) (v : Fin n → F) :
    (decodeEquation n (equation alphabet oracle (List.ofFn t,context))).Holds v ↔
      CSP.AffineLearning.linearValue c v=b := by
  rw [decode_equation_ofFn alphabet oracle context o ho t]
  exact CSP.AffineLearning.equationFromOutside_correct alphabet complete o c b horacle t houtside v


theorem coefficients_length (alphabet : List F) (oracle : List F × C → Bool) (input : List F × C) :
    (coefficients alphabet oracle input).length=input.1.length := by
  have h:=RationalRowMachine.mapFrom_ofFn (coefficientEntry alphabet oracle) input 0 input.1.length input.1.get
  rw [List.ofFn_get] at h
  rw [coefficients,h,List.length_ofFn]

theorem candidates_length_le (alphabet : List F) (complete : ∀ a,a∈alphabet)
    (oracle : List F × C → Bool) (input : ℕ × (List F × C)) :
    (candidates alphabet oracle input).length+1≤alphabet.length := by
  simpa only [candidates,List.length_map] using
    CSP.AffineLearning.correction_candidates_length_add_one_le alphabet complete (old input)

end ImpDichotomy.Complexity.AnchoredAffineLearningMachine


namespace ImpDichotomy.Complexity.AnchoredAffineLearningMachine

open Algebra CSP CSP.PrimeAffine

variable {C : Type} {p n k : ℕ} [Fact p.Prime]

/-- Compatibility of the actual prime extension supplies the affine equation;
it is not a supplied affine-table principle. The execution certificate remains
`computableInPolyTime`, with the actual total queried program as input. -/
theorem prime_extension_correct (hk : 2≤k)
    (hid : IsIdempotent (sumOperation (G := (Fin n → ZMod p) × ZMod p) (k := k)))
    {R : Set ((Fin n → ZMod p) × ZMod p)}
    (hR : IsSubuniverse (sumOperation (G := (Fin n → ZMod p) × ZMod p) (k := k)) R)
    (hproj : FullFirstProjection R) (alphabet : List (ZMod p)) (complete : ∀ a,a∈alphabet)
    (oracle : List (ZMod p) × C → Bool) (context : C) (o : (Fin n → ZMod p) → Bool)
    (ho : ∀ v,oracle (List.ofFn v,context)=o v)
    (horacle : ∀ v,o v=true ↔ v∈zeroSection R)
    (t : Fin n → ZMod p) (houtside : o t=false) (v : Fin n → ZMod p) :
    (decodeEquation n (equation alphabet oracle (List.ofFn t,context))).Holds v ↔ v∈zeroSection R := by
  obtain ⟨c,b,heq⟩:=exists_coefficients_of_prime_extension hk hid hR hproj
  have hlin : ∀ v,o v=true ↔ CSP.AffineLearning.linearValue c v=b:=
    fun v => (horacle v).trans (heq v)
  have hout : CSP.AffineLearning.linearValue c t≠b := by
    intro ht
    have htrue:=(hlin t).mpr ht
    rw [houtside] at htrue
    exact Bool.false_ne_true htrue
  exact (equation_correct alphabet complete oracle context o ho c b hlin t hout v).trans (heq v).symm

end ImpDichotomy.Complexity.AnchoredAffineLearningMachine
