import ImpDichotomy.Complexity.ArcSupportCorrectness
import ImpDichotomy.Complexity.MachineContextFilter

/-! # Actual simultaneous arc-consistency passes

Every variable retains its original finite subset letter during the pass.
All support tests consult the unchanged input domain table, so updates are
simultaneous, exactly as CSP.arcFilter. Indices are binary stack values and
the explicit domain list supplies every variable iteration.
-/

namespace ImpDichotomy.Complexity.ArcPassMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Constraints := List BinaryInput.Unbounded.ConstraintData
abbrev Context := Constraints × List (Finset D)
abbrev constraintsEncoding := FoldMachine.listEncoding RawConstraintMachine.constraintEncoding
def encoding := ProductMachine.encoding constraintsEncoding (DomainTableMachine.encoding (D := D))
def valueContextEncoding := ProductMachine.encoding finEncodingNatBool (encoding (D := D))
def valueEncoding := ProductMachine.encoding (singletonEncoding D) (valueContextEncoding (D := D))

noncomputable def supportsAll (Γ : Language D) (pair : D × (ℕ × Context (D := D))) : Bool :=
  pair.2.2.1.all (fun c => ArcSupportMachine.supports Γ (c,(pair.2.1,(pair.1,pair.2.2.2))))

noncomputable def supportsAllComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (valueEncoding (D := D)) finEncodingBoolBool (supportsAll Γ) := by
  have hb := productFirstTotalComputableInPolyTime (singletonEncoding D) (valueContextEncoding (D := D))
  have ht := productSecondTotalComputableInPolyTime (singletonEncoding D) (valueContextEncoding (D := D))
  have hx := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool (encoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool (encoding (D := D)))
  have hconstraints := MachineComposition.comp hc (productFirstTotalComputableInPolyTime constraintsEncoding (DomainTableMachine.encoding (D := D)))
  have hdomains := MachineComposition.comp hc (productSecondTotalComputableInPolyTime constraintsEncoding (DomainTableMachine.encoding (D := D)))
  have hquery := fanoutComputableInPolyTime ProductMachine.Symbol.separator hx
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hdomains)
  have h := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hconstraints hquery)
    (ContextBooleanScanMachine.allComputableInPolyTime RawConstraintMachine.constraintEncoding
      (ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding (singletonEncoding D) (DomainTableMachine.encoding (D := D))))
      (ArcSupportMachine.supports Γ) (ArcSupportMachine.supportsComputableInPolyTime Γ))
  exact h

def entryEncoding := ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D)) (valueContextEncoding (D := D))

noncomputable def filterDomain (Γ : Language D) (pair : Finset D × (ℕ × Context (D := D))) : Finset D :=
  (pair.1.toList.filter (fun b => supportsAll Γ (b,pair.2))).toFinset

noncomputable def filterComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (entryEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D)) (filterDomain Γ) := by
  have hS := productFirstTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) (valueContextEncoding (D := D))
  have hctx := productSecondTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) (valueContextEncoding (D := D))
  have hlist := MachineComposition.comp hS (finiteInputFunctionComputableInPolyTime
    (LabeledPolynomialMachine.valuesEncoding (D := D)) .separator (fun S : Finset D => S.toList))
  have hfilter := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hlist hctx)
    (ContextFilterMachine.computableInPolyTime (singletonEncoding D) (valueContextEncoding (D := D))
      (supportsAll Γ) (supportsAllComputableInPolyTime Γ))
  exact MachineComposition.comp hfilter (DomainTableMachine.collectComputableInPolyTime (D := D))

noncomputable def pass (Γ : Language D) (pair : Context (D := D)) : List (Finset D) :=
  IndexedContextMapMachine.mapFrom (filterDomain Γ) pair 0 pair.2

noncomputable def computableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (encoding (D := D)) (DomainTableMachine.encoding (D := D)) (pass Γ) := by
  have hd := productSecondTotalComputableInPolyTime constraintsEncoding (DomainTableMachine.encoding (D := D))
  have hi := fanoutComputableInPolyTime ProductMachine.Symbol.separator hd (idComputableInPolyTime (encoding (D := D)))
  exact MachineComposition.comp hi (IndexedContextMapMachine.computableInPolyTime
    (DomainTableMachine.elementEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D)) (encoding (D := D))
    (filterDomain Γ) (filterComputableInPolyTime Γ))

theorem mem_filterDomain (Γ : Language D) (S : Finset D) (x : ℕ) (constraints : Constraints)
    (domains : List (Finset D)) (b : D) :
    b∈filterDomain Γ (S,(x,(constraints,domains))) ↔ b∈S ∧
      ∀c∈constraints,ArcSupportMachine.supports Γ (c,(x,(b,domains)))=true := by
  simp only [filterDomain,List.mem_toFinset,List.mem_filter,Finset.mem_toList,supportsAll,List.all_eq_true]

theorem filter_subset (Γ : Language D) (S : Finset D) (x : ℕ) (constraints : Constraints) (domains : List (Finset D)) :
    filterDomain Γ (S,(x,(constraints,domains)))⊆S :=
  fun _ h => ((mem_filterDomain Γ _ _ _ _ _).mp h).1

theorem pass_length (Γ : Language D) (pair : Context (D := D)) : (pass Γ pair).length=pair.2.length := by
  have h := RationalRowMachine.mapFrom_ofFn (filterDomain Γ) pair 0 pair.2.length pair.2.get
  rw [List.ofFn_get] at h
  rw [pass,h,List.length_ofFn]

theorem pass_canonical {Γ : Language D} {n : ℕ} (P : Instance Γ (Fin n)) (domains : CSP.Domains (Fin n) D) :
    pass Γ (P.constraints.map BinaryInput.Unbounded.eraseConstraint,List.ofFn domains)=List.ofFn (CSP.arcFilter P domains) := by
  rw [pass,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext x
  apply Finset.ext
  intro b
  rw [mem_filterDomain,CSP.mem_arcFilter_iff]
  simp only [Nat.zero_add]
  apply and_congr_right
  intro _
  constructor
  · intro h c hc
    simpa only [ArcSupportMachine.supports_canonical] using
      h (BinaryInput.Unbounded.eraseConstraint c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
  · intro h raw hraw
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hraw
    simpa only [ArcSupportMachine.supports_canonical] using h c hc

end ImpDichotomy.Complexity.ArcPassMachine
