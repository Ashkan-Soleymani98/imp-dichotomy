import ImpDichotomy.Complexity.AffineEquationTransportCorrectness
import ImpDichotomy.Complexity.HeterogeneousEquationRecipes

/-! # Actual learned-equation output on binary global column names

Each supplied column name is copied verbatim. Finite-field coefficients and
the shifted target are emitted as reduced binary residues. The dual solver's
success flag remains explicit on malformed or dependent raw inputs.
-/

namespace ImpDichotomy.Complexity.AffineSparseEquationMachine

open Turing Computability MachineComposition IndexedPrimeEquationMachine

variable (p : ℕ) [Fact p.Prime]

abbrev vectorEncoding := FiniteFieldRowMachine.coefficientsEncoding (F := ZMod p)
def termEntryEncoding := ProductMachine.encoding finEncodingNatBool
  (ProductMachine.encoding finEncodingNatBool (vectorEncoding p))

def termEntry (input : ℕ × (ℕ × List (ZMod p))) : SparseTerm :=
  (input.1,(input.2.2[input.2.1]?.getD 0).val)

noncomputable def termEntryComputableInPolyTime :
    TM2ComputableInPolyTime (termEntryEncoding p) termEncoding (termEntry p) := by
  have hx:=productFirstTotalComputableInPolyTime finEncodingNatBool (ProductMachine.encoding finEncodingNatBool (vectorEncoding p))
  have hc:=productSecondTotalComputableInPolyTime finEncodingNatBool (ProductMachine.encoding finEncodingNatBool (vectorEncoding p))
  have hi:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool (vectorEncoding p))
  have hv:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool (vectorEncoding p))
  have ha:=MachineComposition.comp (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hi)
    (ListIndexMachine.computableInPolyTime (singletonEncoding (ZMod p))))
    (optionGetDComputableInPolyTime (singletonEncoding (ZMod p)) (0 : ZMod p))
  have hn:=MachineComposition.comp ha (finiteInputFunctionComputableInPolyTime finEncodingNatBool false (fun a : ZMod p => a.val))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hn

def terms (input : List ℕ × List (ZMod p)) : List SparseTerm :=
  IndexedContextMapMachine.mapFrom (termEntry p) input.2 0 input.1

noncomputable def termsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding UnboundedParserMachine.natListEncoding (vectorEncoding p))
      (FoldMachine.listEncoding termEncoding) (terms p) :=
  IndexedContextMapMachine.computableInPolyTime finEncodingNatBool termEncoding (vectorEncoding p)
    (termEntry p) (termEntryComputableInPolyTime p)

def inputEncoding := ProductMachine.encoding UnboundedParserMachine.natListEncoding
  (AffineEquationTransportMachine.inputEncoding (F := ZMod p))
def resultEncoding := ProductMachine.encoding finEncodingBoolBool equationEncoding

noncomputable def write (input : List ℕ × AffineEquationTransportMachine.Input (F := ZMod p)) : Bool × Equation :=
  let result:=AffineEquationTransportMachine.transport input.2
  (result.1,(p,(result.2.1.val,terms p (input.1,result.2.2))))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding p) resultEncoding (write p) := by
  let ei:=AffineEquationTransportMachine.inputEncoding (F := ZMod p)
  have hc:=productFirstTotalComputableInPolyTime UnboundedParserMachine.natListEncoding ei
  have hi:=productSecondTotalComputableInPolyTime UnboundedParserMachine.natListEncoding ei
  have ho:=MachineComposition.comp hi (AffineEquationTransportMachine.computableInPolyTime (F := ZMod p))
  have hf:=MachineComposition.comp ho (productFirstTotalComputableInPolyTime finEncodingBoolBool (FiniteFieldRowMachine.rowEncoding (F := ZMod p)))
  have hr:=MachineComposition.comp ho (productSecondTotalComputableInPolyTime finEncodingBoolBool (FiniteFieldRowMachine.rowEncoding (F := ZMod p)))
  have hb:=MachineComposition.comp hr (productFirstTotalComputableInPolyTime (singletonEncoding (ZMod p)) (vectorEncoding p))
  have hn:=MachineComposition.comp hb (finiteInputFunctionComputableInPolyTime finEncodingNatBool false (fun a : ZMod p => a.val))
  have ha:=MachineComposition.comp hr (productSecondTotalComputableInPolyTime (singletonEncoding (ZMod p)) (vectorEncoding p))
  have ht:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc ha) (termsComputableInPolyTime p)
  have hp:=constantEncodedComputableInPolyTime (inputEncoding p) finEncodingNatBool p
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn ht))

variable {n k : ℕ}

theorem terms_ofFn (columns : Fin n → ℕ) (a : Fin n → ZMod p) :
    terms p (List.ofFn columns,List.ofFn a)=List.ofFn (fun j => (columns j,(a j).val)) := by
  rw [terms,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [termEntry,Nat.zero_add,List.getElem?_ofFn,Fin.is_lt,dif_pos,Option.getD_some]

theorem write_spec (columns : Fin n → ℕ) (point : Fin n → ZMod p) (basis : Fin k → Fin n → ZMod p)
    (hlin : LinearIndependent (ZMod p) basis) (labels : Fin k → ℕ) (anchor c : Fin k → ZMod p) (target : ZMod p) :
    ∃ a : Fin n → ZMod p,(∀ i,AffineEquationTransport.dot a (basis i)=c i) ∧
      write p (List.ofFn columns,AffineEquationTransportMachine.canonicalInput point basis labels anchor c target)=
        (true,(p,((AffineEquationTransport.globalTarget point a anchor c target).val,
          List.ofFn (fun j => (columns j,(a j).val))))) := by
  obtain ⟨a,ha,hout⟩:=AffineEquationTransportMachine.transport_spec point basis hlin labels anchor c target
  refine ⟨a,ha,?_⟩
  rw [write,hout]
  simp only [FiniteFieldRowMachine.canonical,AffineEquationTransport.transportedRow,terms_ofFn]

theorem sparse_holds_iff (columns : Fin n → ℕ) (a : Fin n → ZMod p) (rhs : ZMod p)
    (values : ∀ q : ℕ,ℕ → ZMod q) :
    Equation.Holds (p,(rhs.val,List.ofFn (fun j => (columns j,(a j).val)))) values ↔
      AffineEquationTransport.dot a (fun j => values p (columns j))=rhs := by
  simp only [Equation.Holds,List.map_ofFn,List.sum_ofFn,Function.comp_def,ZMod.natCast_zmod_val,AffineEquationTransport.dot]

theorem write_correct (columns : Fin n → ℕ) (point : Fin n → ZMod p) (basis : Fin k → Fin n → ZMod p)
    (hlin : LinearIndependent (ZMod p) basis) (labels : Fin k → ℕ) (anchor c : Fin k → ZMod p) (target : ZMod p) :
    ∃ a : Fin n → ZMod p,
      write p (List.ofFn columns,AffineEquationTransportMachine.canonicalInput point basis labels anchor c target)=
        (true,(p,((AffineEquationTransport.globalTarget point a anchor c target).val,
          List.ofFn (fun j => (columns j,(a j).val))))) ∧
      ∀ (z : Fin k → ZMod p) (values : ∀ q : ℕ,ℕ → ZMod q),
        (∀ j,values p (columns j)=AffineEquationTransport.parameterize point basis z j) →
        (Equation.Holds (p,((AffineEquationTransport.globalTarget point a anchor c target).val,
          List.ofFn (fun j => (columns j,(a j).val)))) values ↔
          (CSP.AffineLearning.AnchoredEquation.mk anchor c target).Holds z) := by
  obtain ⟨a,ha,hout⟩:=write_spec p columns point basis hlin labels anchor c target
  refine ⟨a,hout,?_⟩
  intro z values hvalues
  rw [sparse_holds_iff p,show (fun j => values p (columns j))=AffineEquationTransport.parameterize point basis z from funext hvalues]
  exact AffineEquationTransport.transportedRow_correct point a basis anchor c target ha z

end ImpDichotomy.Complexity.AffineSparseEquationMachine
