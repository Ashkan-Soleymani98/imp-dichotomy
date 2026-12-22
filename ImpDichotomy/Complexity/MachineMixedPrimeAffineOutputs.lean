import ImpDichotomy.Complexity.MachinePrimeAffineOutputs
import ImpDichotomy.Complexity.MachineEncodedFiniteFamily
import ImpDichotomy.Complexity.MachinePrimePaletteGaussian
import ImpDichotomy.Complexity.FiniteFieldAffineSpec

/-!
# Actual mixed-prime affine point and basis block output

Every prime has one tagged block of reduced binary residues. The block
decoder gives exactly the independent finite-field affine output. Mixed
characteristics use separate coefficient fields, and the global success
flag is the checked conjunction of their Gaussian feasibility results.
-/

namespace ImpDichotomy.Complexity.MixedPrimeAffineOutputMachine

open Turing Computability MachineComposition IndexedPrimeEquationMachine

abbrev Block := ℕ × PrimeAffineOutputMachine.NaturalOutput
def blocksEncoding := FoldMachine.listEncoding PrimeAffineOutputMachine.taggedEncoding
def resultEncoding := ProductMachine.encoding finEncodingBoolBool blocksEncoding

variable (s : Finset ℕ) (hp : ∀ p∈s,p.Prime)

noncomputable def block (q : s) : Output → Block := by
  letI : Fact q.val.Prime := ⟨hp q.val q.property⟩
  exact PrimeAffineOutputMachine.output q.val

noncomputable def blockComputableInPolyTime (q : s) :
    TM2ComputableInPolyTime outputEncoding PrimeAffineOutputMachine.taggedEncoding (block s hp q) := by
  letI : Fact q.val.Prime := ⟨hp q.val q.property⟩
  exact PrimeAffineOutputMachine.computableInPolyTime q.val

noncomputable def functions : List (Output → Block) := s.attach.toList.map (block s hp)
noncomputable def blocks (data : Output) : List Block := EncodedFiniteFamilyMachine.run (functions s hp) data

noncomputable def blocksComputableInPolyTime : TM2ComputableInPolyTime outputEncoding blocksEncoding (blocks s hp) := by
  have hfs : ∀ f∈functions s hp,Nonempty (TM2ComputableInPolyTime outputEncoding PrimeAffineOutputMachine.taggedEncoding f) := by
    intro f hf
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp hf
    exact ⟨blockComputableInPolyTime s hp q⟩
  exact EncodedFiniteFamilyMachine.computableInPolyTime outputEncoding PrimeAffineOutputMachine.taggedEncoding
    ProductMachine.Symbol.separator _ (fun f hf => Classical.choice (hfs f hf))

noncomputable def run (data : Output) : Bool × List Block :=
  (PrimePaletteGaussianMachine.run s hp data,blocks s hp data)

noncomputable def computableInPolyTime : TM2ComputableInPolyTime outputEncoding resultEncoding (run s hp) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (PrimePaletteGaussianMachine.computableInPolyTime s hp) (blocksComputableInPolyTime s hp)

theorem blocks_eq (data : Output) : blocks s hp data=s.attach.toList.map (fun q => block s hp q data) := by
  simp only [blocks,functions,EncodedFiniteFamilyMachine.run,List.map_map,Function.comp_def]

theorem blocks_length (data : Output) : (blocks s hp data).length=s.card := by
  rw [blocks_eq]
  simp only [List.length_map,Finset.length_toList,Finset.card_attach]

theorem block_mem (data : Output) (q : s) : block s hp q data∈blocks s hp data := by
  rw [blocks_eq]
  exact List.mem_map.mpr ⟨q,Finset.mem_toList.mpr (Finset.mem_attach _ _),rfl⟩

theorem block_tag (data : Output) (q : s) : (block s hp q data).1=q.val := rfl

theorem block_spec (data : Output) (q : s) :
    letI : Fact q.val.Prime := ⟨hp q.val q.property⟩
    FiniteFieldBasisMachine.AffineOutputSpec
      ((PrimeSparseMatrixMachine.equations q.val data).map (PrimeSparseMatrixMachine.vectorEquation q.val data.1))
      (PrimeAffineOutputMachine.decodeOutput q.val (block s hp q data).2) := by
  letI : Fact q.val.Prime := ⟨hp q.val q.property⟩
  rw [block,PrimeAffineOutputMachine.decode_output]
  exact FiniteFieldBasisMachine.output_affine_spec _

theorem block_direction_count (data : Output) (q : s) :
    (block s hp q data).2.2.length≤data.1.length := by
  letI : Fact q.val.Prime := ⟨hp q.val q.property⟩
  obtain ⟨indices,directions,hout,_,_,_,hcount,_,_⟩:=block_spec s hp data q
  have hlen:=congrArg List.length hout
  simp only [PrimeAffineOutputMachine.decodeOutput,List.length_map] at hlen
  rw [hlen]
  exact hcount

theorem block_direction_length (data : Output) (q : s) (v : ℕ × List ℕ)
    (hv : v∈(block s hp q data).2.2) : v.2.length=data.1.length := by
  letI : Fact q.val.Prime := ⟨hp q.val q.property⟩
  obtain ⟨indices,directions,hout,_,_,_,_,_,_⟩:=block_spec s hp data q
  have hm : (v.1,v.2.map (fun a : ℕ => (a : ZMod q.val)))∈
      (PrimeAffineOutputMachine.decodeOutput q.val (block s hp q data).2).2 :=
    List.mem_map.mpr ⟨v,hv,rfl⟩
  rw [hout] at hm
  obtain ⟨j,_,he⟩:=List.mem_map.mp hm
  have hlen:=congrArg (fun v : ℕ × List (ZMod q.val) => v.2.length) he
  simpa only [List.length_map,List.length_ofFn] using hlen.symm

theorem block_point_length (data : Output) (q : s) : (block s hp q data).2.1.2.length=data.1.length := by
  letI : Fact q.val.Prime := ⟨hp q.val q.property⟩
  simpa only [block,PrimeAffineOutputMachine.output,PrimeAffineOutputMachine.encodeOutput,
    PrimeAffineOutputMachine.fieldOutput,FiniteFieldBasisMachine.output,List.length_map] using
    FiniteFieldPinMachine.findSolution_length (data.1.map (fun _ => ()),PrimeSparseMatrixMachine.matrix q.val data)

theorem success_iff (data : Output) (hn : data.1.Nodup)
    (hprimes : ∀ e∈data.2,e.1∈s) (hterms : ∀ e∈data.2,∀ t∈e.2.2,t.1∈data.1) :
    (run s hp data).1=true ↔ ∃ values : ∀ p : ℕ,ℕ → ZMod p,∀ e∈data.2,e.Holds values :=
  PrimePaletteGaussianMachine.correct s hp data hn hprimes hterms

end ImpDichotomy.Complexity.MixedPrimeAffineOutputMachine
