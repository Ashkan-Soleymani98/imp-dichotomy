import ImpDichotomy.Complexity.PartialCoordinatePinDictionary
import ImpDichotomy.Complexity.MachineArcPass
import ImpDichotomy.Complexity.MachineLinearFibre

/-!+# Binary named partial-coordinate pins

Each pin is a variable name, prime, local coordinate and residue. All pins
at a declared name are intersected, using its unchanged input domain as
the quotient-chart reference. Constraints and undeclared slots are retained.
-/

namespace ImpDichotomy.Complexity.PartialCoordinatePinMachine

open Turing Computability MachineComposition PartialCoordinatePinDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Pin := ℕ × CoordinateKey
def pinEncoding := ProductMachine.encoding finEncodingNatBool coordinateEncoding
def pinsEncoding := FoldMachine.listEncoding pinEncoding
def candidateEncoding := ProductMachine.encoding (singletonEncoding D)
  (ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D)) finEncodingNatBool)
def testEncoding := ProductMachine.encoding pinEncoding (candidateEncoding (D := D))

noncomputable def test (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (data : Pin × (D × (Finset D × ℕ))) : Bool :=
  if data.1.1 = data.2.2.2 then
    accepts w hm (data.2.2.1,(data.2.1,data.1.2)) else true

noncomputable def testComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (testEncoding (D := D)) finEncodingBoolBool (test w hm) := by
  have hp := productFirstTotalComputableInPolyTime pinEncoding (candidateEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime pinEncoding (candidateEncoding (D := D))
  have hname := MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingNatBool coordinateEncoding)
  have hkey := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingNatBool coordinateEncoding)
  have ha := MachineComposition.comp hc (productFirstTotalComputableInPolyTime (singletonEncoding D)
    (ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D)) finEncodingNatBool))
  have hsn := MachineComposition.comp hc (productSecondTotalComputableInPolyTime (singletonEncoding D)
    (ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D)) finEncodingNatBool))
  have hS := MachineComposition.comp hsn (productFirstTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) finEncodingNatBool)
  have hn := MachineComposition.comp hsn (productSecondTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) finEncodingNatBool)
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hname hn) natEqualityComputableInPolyTime
  have hlookup := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hS
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hkey))
      (PartialCoordinatePinDictionary.computableInPolyTime w hm)
  simpa only [test,Function.comp_apply,decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator heq hlookup
      (constantEncodedComputableInPolyTime _ finEncodingBoolBool true)

def indexedPinsEncoding := ProductMachine.encoding finEncodingNatBool pinsEncoding
def valueContextEncoding := ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D)) indexedPinsEncoding
def valueEncoding := ProductMachine.encoding (singletonEncoding D) (valueContextEncoding (D := D))

noncomputable def acceptsValue (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (data : D × (Finset D × (ℕ × List Pin))) : Bool :=
  data.2.2.2.all (fun pin => test w hm (pin,(data.1,(data.2.1,data.2.2.1))))

noncomputable def acceptsValueComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (valueEncoding (D := D)) finEncodingBoolBool (acceptsValue w hm) := by
  have ha := productFirstTotalComputableInPolyTime (singletonEncoding D) (valueContextEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime (singletonEncoding D) (valueContextEncoding (D := D))
  have hS := MachineComposition.comp hc (productFirstTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) indexedPinsEncoding)
  have hnp := MachineComposition.comp hc (productSecondTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) indexedPinsEncoding)
  have hn := MachineComposition.comp hnp (productFirstTotalComputableInPolyTime finEncodingNatBool pinsEncoding)
  have hps := MachineComposition.comp hnp (productSecondTotalComputableInPolyTime finEncodingNatBool pinsEncoding)
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator ha
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hS hn)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hps hctx)
    (ContextBooleanScanMachine.allComputableInPolyTime pinEncoding (candidateEncoding (D := D))
      (test w hm) (testComputableInPolyTime w hm))

noncomputable def filterDomain (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (data : Finset D × (ℕ × List Pin)) : Finset D :=
  (data.1.toList.filter (fun a => acceptsValue w hm (a,data))).toFinset

noncomputable def filterComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (valueContextEncoding (D := D))
      (DomainTableMachine.elementEncoding (D := D)) (filterDomain w hm) := by
  have hS := productFirstTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) indexedPinsEncoding
  have hlist := MachineComposition.comp hS (finiteInputFunctionComputableInPolyTime
    (LabeledPolynomialMachine.valuesEncoding (D := D)) .separator (fun S : Finset D => S.toList))
  have hfilter := MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hlist (idComputableInPolyTime (valueContextEncoding (D := D))))
      (ContextFilterMachine.computableInPolyTime (singletonEncoding D) (valueContextEncoding (D := D))
        (acceptsValue w hm) (acceptsValueComputableInPolyTime w hm))
  exact MachineComposition.comp hfilter (DomainTableMachine.collectComputableInPolyTime (D := D))

abbrev Context := List ℕ × List Pin
def contextEncoding := ProductMachine.encoding FiniteSupportMachine.encoding pinsEncoding
def indexedContextEncoding := ProductMachine.encoding finEncodingNatBool contextEncoding
def entryEncoding := ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D)) indexedContextEncoding

noncomputable def entry (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (data : Finset D × (ℕ × Context)) : Finset D :=
  if ListMembershipMachine.contains (data.2.2.1,data.2.1) then
    filterDomain w hm (data.1,(data.2.1,data.2.2.2)) else data.1

noncomputable def entryComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (entryEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D)) (entry w hm) := by
  have hS := productFirstTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) indexedContextEncoding
  have hic := productSecondTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) indexedContextEncoding
  have hi := MachineComposition.comp hic (productFirstTotalComputableInPolyTime finEncodingNatBool contextEncoding)
  have hc := MachineComposition.comp hic (productSecondTotalComputableInPolyTime finEncodingNatBool contextEncoding)
  have hn := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding pinsEncoding)
  have hp := MachineComposition.comp hc (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding pinsEncoding)
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hi)
    (ListMembershipMachine.containsComputableInPolyTime finEncodingNatBool natEqualityComputableInPolyTime)
  have hy := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hS
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hp)) (filterComputableInPolyTime w hm)
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator htest hy hS

noncomputable def domains (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (data : List (Finset D) × Context) : List (Finset D) :=
  IndexedContextMapMachine.mapFrom (entry w hm) data.2 0 data.1

noncomputable def domainsComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) contextEncoding)
      (DomainTableMachine.encoding (D := D)) (domains w hm) :=
  IndexedContextMapMachine.computableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (DomainTableMachine.elementEncoding (D := D)) contextEncoding (entry w hm) (entryComputableInPolyTime w hm)

def encoding := ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) pinsEncoding

noncomputable def pinInstance (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (data : ScopedInstanceMachine.Data (D := D) × List Pin) : ScopedInstanceMachine.Data (D := D) :=
  (data.1.1,(domains w hm (data.1.2.1,(data.1.1,data.2)),data.1.2.2))

noncomputable def computableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (encoding (D := D)) (ScopedInstanceMachine.encoding (D := D)) (pinInstance w hm) := by
  have hr := productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) pinsEncoding
  have hp := productSecondTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) pinsEncoding
  have hv := MachineComposition.comp hr (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have ht := MachineComposition.comp hr (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hnew := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hp)) (domainsComputableInPolyTime w hm)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnew hc)

theorem mem_filterDomain (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : Finset D)
    (name : ℕ) (pins : List Pin) (a : D) :
    a ∈ filterDomain w hm (S,(name,pins)) ↔ a ∈ S ∧
      ∀ pin ∈ pins, pin.1 = name → accepts w hm (S,(a,pin.2)) = true := by
  classical
  simp only [filterDomain,List.mem_toFinset,List.mem_filter,Finset.mem_toList,acceptsValue,List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro h pin hp he
    simpa only [test,he,if_true] using h pin hp
  · intro h pin hp
    by_cases he : pin.1 = name
    · simpa only [test,he,if_true] using h pin hp he
    · simp only [test,he,if_false]

theorem filter_subset (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : Finset D)
    (name : ℕ) (pins : List Pin) : filterDomain w hm (S,(name,pins)) ⊆ S :=
  fun _ ha => ((mem_filterDomain w hm S name pins _).mp ha).1

@[simp] theorem filter_nil (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : Finset D) (name : ℕ) :
    filterDomain w hm (S,(name,[])) = S := by
  classical
  ext a
  simp only [mem_filterDomain,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]

theorem domains_length (w : (Fin m → D) → D) (hm : 2 ≤ m) (data : List (Finset D) × Context) :
    (domains w hm data).length = data.1.length := by
  have h := RationalRowMachine.mapFrom_ofFn (entry w hm) data.2 0 data.1.length data.1.get
  rw [List.ofFn_get] at h
  rw [domains,h,List.length_ofFn]

end ImpDichotomy.Complexity.PartialCoordinatePinMachine
