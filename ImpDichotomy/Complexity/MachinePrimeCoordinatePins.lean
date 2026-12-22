import ImpDichotomy.Complexity.MachinePartialCoordinatePins

/-! # Fixed-prime field pins to literal named binary coordinate pins -/

namespace ImpDichotomy.Complexity.PrimeCoordinatePinMachine

open Turing Computability MachineComposition

abbrev Name := ℕ × ℕ
def nameEncoding := ProductMachine.encoding finEncodingNatBool finEncodingNatBool

variable (p : ℕ) [Fact p.Prime]

abbrev FieldPin := Name × ZMod p
def fieldPinEncoding := ProductMachine.encoding nameEncoding (singletonEncoding (ZMod p))
def fieldPinsEncoding := FoldMachine.listEncoding (fieldPinEncoding p)

def pin (data : FieldPin p) : PartialCoordinatePinMachine.Pin :=
  (data.1.1,(p,(data.1.2,data.2.val)))

def pins (data : List (FieldPin p)) : List PartialCoordinatePinMachine.Pin := data.map (pin p)

noncomputable def pinComputableInPolyTime :
    TM2ComputableInPolyTime (fieldPinEncoding p) PartialCoordinatePinMachine.pinEncoding (pin p) := by
  have hn := productFirstTotalComputableInPolyTime nameEncoding (singletonEncoding (ZMod p))
  have hv := productSecondTotalComputableInPolyTime nameEncoding (singletonEncoding (ZMod p))
  have hx := MachineComposition.comp hn (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hj := MachineComposition.comp hn (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hr := MachineComposition.comp hv (finiteInputFunctionComputableInPolyTime finEncodingNatBool false
    (fun value : ZMod p => value.val))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hx
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator
      (constantEncodedComputableInPolyTime (fieldPinEncoding p) finEncodingNatBool p)
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hj hr))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (fieldPinsEncoding p) PartialCoordinatePinMachine.pinsEncoding (pins p) :=
  encodedListMapComputableInPolyTime (fieldPinEncoding p) PartialCoordinatePinMachine.pinEncoding
    (pin p) (pinComputableInPolyTime p)

omit [Fact p.Prime] in
@[simp] theorem pins_map (data : List (FieldPin p)) :
    pins p data = data.map (fun data => (data.1.1,(p,(data.1.2,data.2.val)))) := rfl

omit [Fact p.Prime] in
theorem pins_ofFn {n : ℕ} (names : Fin n → Name) (values : Fin n → ZMod p) :
    pins p (List.ofFn (fun j => (names j,values j))) =
      List.ofFn (fun j => ((names j).1,(p,((names j).2,(values j).val)))) := by
  rw [pins,List.map_ofFn]
  rfl

omit [Fact p.Prime] in
theorem mem_pins (data : List (FieldPin p)) (out : PartialCoordinatePinMachine.Pin) :
    out ∈ pins p data ↔ ∃ name value,(name,value) ∈ data ∧
      (name.1,(p,(name.2,value.val))) = out := by
  simp only [pins,List.mem_map]
  constructor
  · rintro ⟨⟨name,value⟩,hm,he⟩
    exact ⟨name,value,hm,he⟩
  · rintro ⟨name,value,hm,he⟩
    exact ⟨(name,value),hm,he⟩

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

def encoding := ProductMachine.encoding (fieldPinsEncoding p) (ScopedInstanceMachine.encoding (D := D))

noncomputable def pinInstance (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (data : List (FieldPin p) × ScopedInstanceMachine.Data (D := D)) : ScopedInstanceMachine.Data (D := D) :=
  PartialCoordinatePinMachine.pinInstance w hm (data.2,pins p data.1)

noncomputable def pinInstanceComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (encoding (D := D) p) (ScopedInstanceMachine.encoding (D := D)) (pinInstance p w hm) := by
  have hp := MachineComposition.comp
    (productFirstTotalComputableInPolyTime (fieldPinsEncoding p) (ScopedInstanceMachine.encoding (D := D)))
      (computableInPolyTime p)
  have hr := productSecondTotalComputableInPolyTime (fieldPinsEncoding p) (ScopedInstanceMachine.encoding (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hp)
    (PartialCoordinatePinMachine.computableInPolyTime w hm)

end ImpDichotomy.Complexity.PrimeCoordinatePinMachine
