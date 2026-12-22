import ImpDichotomy.Complexity.MachinePartitionFiberBlocks
import ImpDichotomy.Complexity.MachinePartitionAssignedVariables

/-! # Actual pinned matching-class domain arrays

The current variable scope, complete partition state and binary pin index
are stack inputs. Variables outside the projection retain their old domain;
the pinned variable becomes its singleton and other projected variables use
the same labelled block. No decision procedure or cost oracle is assumed.
-/

namespace ImpDichotomy.Complexity.PartitionFiberDomainsMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {k : ℕ}

abbrev Context := List ℕ × (PartitionUpdateMachine.State (D := D) (k := k) × (ℕ × D))
def contextEncoding := ProductMachine.encoding FiniteSupportMachine.encoding
  (ProductMachine.encoding (PartitionUpdateMachine.stateEncoding (D := D) (k := k)) (NumberedPinMachine.pinEncoding (D := D)))
def entryEncoding := ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D))
  (ProductMachine.encoding finEncodingNatBool (contextEncoding (D := D) (k := k)))

def entry (data : Finset D × (ℕ × Context (D := D) (k := k))) : Finset D :=
  if data.2.1∈data.2.2.1 then
    if data.2.1=data.2.2.2.2.1 then {data.2.2.2.2.2} else
      PartitionFiberBlockMachine.block
        ((PartitionUpdateMachine.lookup (data.2.2.2.2.1,data.2.2.2.1)).getD FinitePartitionMachine.zero,
          ((PartitionUpdateMachine.lookup (data.2.1,data.2.2.2.1)).getD FinitePartitionMachine.zero,data.2.2.2.2.2))
  else data.1

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D) (k := k)) (DomainTableMachine.elementEncoding (D := D)) entry := by
  have hold := productFirstTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (ProductMachine.encoding finEncodingNatBool (contextEncoding (D := D) (k := k)))
  have ht := productSecondTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (ProductMachine.encoding finEncodingNatBool (contextEncoding (D := D) (k := k)))
  have hi := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D) (k := k)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D) (k := k)))
  have hv := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (PartitionUpdateMachine.stateEncoding (D := D) (k := k)) (NumberedPinMachine.pinEncoding (D := D))))
  have hrest := MachineComposition.comp hc (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (PartitionUpdateMachine.stateEncoding (D := D) (k := k)) (NumberedPinMachine.pinEncoding (D := D))))
  have hs := MachineComposition.comp hrest (productFirstTotalComputableInPolyTime (PartitionUpdateMachine.stateEncoding (D := D) (k := k)) (NumberedPinMachine.pinEncoding (D := D)))
  have hpin := MachineComposition.comp hrest (productSecondTotalComputableInPolyTime (PartitionUpdateMachine.stateEncoding (D := D) (k := k)) (NumberedPinMachine.pinEncoding (D := D)))
  have hx := MachineComposition.comp hpin (productFirstTotalComputableInPolyTime finEncodingNatBool (singletonEncoding D))
  have ha := MachineComposition.comp hpin (productSecondTotalComputableInPolyTime finEncodingNatBool (singletonEncoding D))
  have hmember := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hi)
    (ListMembershipMachine.containsComputableInPolyTime finEncodingNatBool natEqualityComputableInPolyTime)
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hx) natEqualityComputableInPolyTime
  have hsingleton := MachineComposition.comp ha (finiteInputFunctionComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) (∅ : Finset D) (fun a : D => {a}))
  have hroot := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hs) (PartitionUpdateMachine.lookupComputableInPolyTime (D := D) (k := k))
  have htarget := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hs) (PartitionUpdateMachine.lookupComputableInPolyTime (D := D) (k := k))
  have hdefault := finiteInputFunctionComputableInPolyTime (FinitePartitionMachine.encoding (D := D) (k := k)) FinitePartitionMachine.zero
    (fun p : Option (FinitePartitionMachine.Code D k) => p.getD FinitePartitionMachine.zero)
  have hr := MachineComposition.comp hroot hdefault
  have hg := MachineComposition.comp htarget hdefault
  have hblock := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg ha)) (PartitionFiberBlockMachine.computableInPolyTime (D := D) (k := k))
  have hinside := ConditionalMachine.branchComputableInPolyTime (entryEncoding (D := D) (k := k)) (DomainTableMachine.elementEncoding (D := D)) .separator heq hsingleton hblock
  simpa only [Function.comp_def,entry,ListMembershipMachine.contains,decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime (entryEncoding (D := D) (k := k)) (DomainTableMachine.elementEncoding (D := D)) .separator hmember hinside hold

def domains (data : List (Finset D) × Context (D := D) (k := k)) : List (Finset D) :=
  IndexedContextMapMachine.mapFrom entry data.2 0 data.1

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (contextEncoding (D := D) (k := k)))
      (DomainTableMachine.encoding (D := D)) domains :=
  IndexedContextMapMachine.computableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (DomainTableMachine.elementEncoding (D := D)) (contextEncoding (D := D) (k := k)) entry entryComputableInPolyTime

theorem entry_canonical {n t : ℕ} (P : CSP.ScopedInstance (Fin n) D) (H : CSP.PartitionState P.domains t)
    (F : P.PartitionFamily t) (hH : ∀x : P.vars,H x.val=some (F x)) (root : P.vars)
    (a : D) (ha : a∈P.domains root.val) (htk : t≤k) (x : Fin n) :
    entry (P.domains x,(x.val,(ScopedTableMachine.scopeData P.vars,(PartitionUpdateMachine.eraseState H htk,(root.val.val,a)))))=
      P.pinnedFiberDomains F root a ha x := by
  have hm : x.val∈ScopedTableMachine.scopeData P.vars ↔ x∈P.vars := by
    rw [PartitionAssignedVariablesMachine.mem_scopeData]
    exact ⟨fun ⟨y,hy,he⟩ => (Fin.ext he : y=x) ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩
  by_cases hx : x∈P.vars
  · rw [entry,if_pos (hm.mpr hx),CSP.ScopedInstance.pinnedFiberDomains,dif_pos hx]
    by_cases hr : x=root.val
    · rw [if_pos (congrArg Fin.val hr),if_pos hr]
    · have hv : x.val≠root.val.val := fun he => hr (Fin.ext he)
      rw [if_neg hv,if_neg hr,PartitionUpdateMachine.lookup_erase,PartitionUpdateMachine.lookup_erase,
        hH root,hH ⟨x,hx⟩]
      simp only [Option.map_some,Option.getD_some]
      exact PartitionFiberBlockMachine.block_canonical (F root) (F ⟨x,hx⟩) htk a ha
  · rw [entry,if_neg (fun h => hx (hm.mp h)),CSP.ScopedInstance.pinnedFiberDomains,dif_neg hx]

theorem domains_canonical {n t : ℕ} (P : CSP.ScopedInstance (Fin n) D) (H : CSP.PartitionState P.domains t)
    (F : P.PartitionFamily t) (hH : ∀x : P.vars,H x.val=some (F x)) (root : P.vars)
    (a : D) (ha : a∈P.domains root.val) (htk : t≤k) :
    domains (List.ofFn P.domains,(ScopedTableMachine.scopeData P.vars,(PartitionUpdateMachine.eraseState H htk,(root.val.val,a))))=
      List.ofFn (P.pinnedFiberDomains F root a ha) := by
  rw [domains,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext x
  simp only [Nat.zero_add]
  exact entry_canonical P H F hH root a ha htk x

end ImpDichotomy.Complexity.PartitionFiberDomainsMachine
