import ImpDichotomy.Complexity.MachineFinitePartitions
import ImpDichotomy.CSP.CheckIrreducibility
import ImpDichotomy.CSP.IrreducibilityBounds
import ImpDichotomy.Complexity.MachineFiniteSupports

/-! # Actual ordered maximal-partition root enumeration

The finite algebra and its subset-indexed maximal-congruence catalogues are
fixed program data. Root indices and current domain tables are variable stack
inputs. The output preserves the exact source root order and labelled blocks.
-/

namespace ImpDichotomy.Complexity.IrreducibilityRootMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {k m n : ℕ}

abbrev Root := ℕ × FinitePartitionMachine.Code D k
def rootEncoding := ProductMachine.encoding finEncodingNatBool (FinitePartitionMachine.encoding (D := D) (k := k))
def rootsEncoding := FoldMachine.listEncoding (rootEncoding (D := D) (k := k))
def inputEncoding := ProductMachine.encoding (FoldMachine.listEncoding finEncodingNatBool) (DomainTableMachine.encoding (D := D))

def atRoot (domain : D ≃ Fin k) (w : (Fin m → D) → D) (data : ℕ × List (Finset D)) : List (Root (D := D) (k := k)) :=
  (FinitePartitionMachine.rootCodes domain w (DomainTableMachine.lookup data)).map (fun F => (data.1,F))

noncomputable def atRootComputableInPolyTime (domain : D ≃ Fin k) (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D)))
      (rootsEncoding (D := D) (k := k)) (atRoot domain w) := by
  have hc := MachineComposition.comp (DomainTableMachine.lookupComputableInPolyTime (D := D))
    (FinitePartitionMachine.rootCodesComputableInPolyTime domain w)
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool (DomainTableMachine.encoding (D := D))
  have hpair := productSwapComputableInPolyTime (FinitePartitionMachine.encoding (D := D) (k := k)) finEncodingNatBool
  have hm := encodedListMapWithContextComputableInPolyTime (FinitePartitionMachine.encoding (D := D) (k := k))
    (rootEncoding (D := D) (k := k)) finEncodingNatBool Prod.swap hpair
  simpa only [Function.comp_def,atRoot] using
    MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hx) hm

def roots (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (data : List ℕ × List (Finset D)) : List (Root (D := D) (k := k)) :=
  data.1.flatMap (fun x => atRoot domain w (x,data.2))

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (inputEncoding (D := D)) (rootsEncoding (D := D) (k := k)) (roots domain w) := by
  have hm := encodedListMapWithContextComputableInPolyTime finEncodingNatBool (rootsEncoding (D := D) (k := k))
    (DomainTableMachine.encoding (D := D)) (atRoot domain w) (atRootComputableInPolyTime domain w)
  simpa only [Function.comp_def,List.flatMap_def] using MachineComposition.comp hm
    (ListFlattenMachine.computableInPolyTime (rootEncoding (D := D) (k := k)))

def eraseRoot (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D)
    (r : CSP.IrreducibilityRoot domain w P) : Root (D := D) (k := k) :=
  (r.1.val.val,FinitePartitionMachine.pad r.2.val.partition
    (r.2.val.number_le_card.trans (by simpa only [Fintype.card_congr domain,Fintype.card_fin] using Finset.card_le_univ (P.domains r.1.val))))

theorem roots_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) :
    roots domain w ((finiteScopeEnumeration P.vars).map (fun x => x.val.val),List.ofFn P.domains)=
      (CSP.irreducibilityRoots domain w P).map (eraseRoot domain w P) := by
  simp only [roots,CSP.irreducibilityRoots,List.flatMap_map,List.map_flatMap]
  congr 1
  funext root
  rw [atRoot,DomainTableMachine.lookup_ofFn]
  simp only [FinitePartitionMachine.rootCodes,List.map_map,Function.comp_def,eraseRoot]
  exact (List.attach_map_val (f := fun p : CSP.CongruenceCodes.MaximalPartition w (P.domains root.val) =>
    (root.val.val,FinitePartitionMachine.pad p.partition
      (p.number_le_card.trans (by simpa only [Fintype.card_congr domain,Fintype.card_fin] using Finset.card_le_univ (P.domains root.val)))))).symm

theorem roots_length_le (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) :
    (roots domain w ((finiteScopeEnumeration P.vars).map (fun x => x.val.val),List.ofFn P.domains)).length≤n*2^(k*k) := by
  rw [roots_canonical,List.length_map]
  exact CSP.irreducibilityRoots_length_le domain w P

end ImpDichotomy.Complexity.IrreducibilityRootMachine
