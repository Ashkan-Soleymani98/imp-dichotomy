import ImpDichotomy.Reduction.Homogeneous.AdditionChainNames
import ImpDichotomy.Complexity.MachineEncodingSize

/-! # A genuine binary TM2 writer for rational scaling by ADD alone

The raw input is a signed binary numerator, a binary natural denominator,
and four binary names (zero, input, output, fresh base). The output includes
the positive-denominator flag, next fresh name, and explicit ternary rows.
The runtime certificate is unconditional, including denominator zero.
-/

namespace ImpDichotomy.Complexity.HomogeneousScalingMachine

open Turing Computability MachineComposition Reduction.Homogeneous.AdditionChains
open HomogeneousAdditionChainMachine (name renameRow)

abbrev Names := ℕ × ℕ × ℕ × ℕ
def namesEncoding := ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding finEncodingNatBool
  (ProductMachine.encoding finEncodingNatBool finEncodingNatBool))
def inputEncoding := ProductMachine.encoding IntMagnitudeMachine.encoding (ProductMachine.encoding finEncodingNatBool namesEncoding)
def outputEncoding := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding finEncodingNatBool HomogeneousAdditionChainMachine.rowsEncoding)

def finishName (n z fresh : ℕ) : ℕ := if n=0 then z else fresh+2*n.size-1

noncomputable def sizeComputableInPolyTime : TM2ComputableInPolyTime finEncodingNatBool finEncodingNatBool Nat.size := by
  have h:=encodingSizeComputableInPolyTime finEncodingNatBool
  change TM2ComputableInPolyTime _ _ (fun n => (encodeNat n).length) at h
  simpa only [PrefixCodec.encodeNat_length] using h

def finishEncoding := ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)

noncomputable def finishComputableInPolyTime : TM2ComputableInPolyTime finishEncoding finEncodingNatBool
    (fun data : ℕ × (ℕ × ℕ) => finishName data.1 data.2.1 data.2.2) := by
  have hn:=productFirstTotalComputableInPolyTime finEncodingNatBool (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
  have hzb:=productSecondTotalComputableInPolyTime finEncodingNatBool (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
  have hz:=MachineComposition.comp hzb (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hb:=MachineComposition.comp hzb (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hsize:=MachineComposition.comp hn sizeComputableInPolyTime
  have htwo:=constantEncodedComputableInPolyTime finishEncoding finEncodingNatBool 2
  have hwidth:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htwo hsize) NatDivisionMachine.mulComputableInPolyTime
  have hend:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hwidth) NatDivisionMachine.addComputableInPolyTime
  have hone:=constantEncodedComputableInPolyTime finishEncoding finEncodingNatBool 1
  have hlast:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hend hone) NatDivisionMachine.subComputableInPolyTime
  have hzero:=constantEncodedComputableInPolyTime finishEncoding finEncodingNatBool 0
  have htest:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hzero) natEqualityComputableInPolyTime
  simpa [Function.comp_def,finishName] using ConditionalMachine.branchComputableInPolyTime finishEncoding finEncodingNatBool .separator htest hz hlast

def write (data : ℤ × (ℕ × Names)) : Bool × (ℕ × List (ℕ × ℕ × ℕ)) :=
  let p:=data.1
  let q:=data.2.1
  let (z,u,s,fresh):=data.2.2
  let middle:=fresh+2*p.natAbs.size
  let a:=finishName p.natAbs z fresh
  let b:=finishName q z middle
  (decide (0<q),(middle+2*q.size,
    (z,z,z)::(HomogeneousAdditionChainMachine.write (p.natAbs,(z,u,fresh)) ++
      HomogeneousAdditionChainMachine.write (q,(z,s,middle)) ++
      [if p<0 then (a,b,z) else (a,z,b)])))

noncomputable def computableInPolyTime : TM2ComputableInPolyTime inputEncoding outputEncoding write := by
  have hp:=productFirstTotalComputableInPolyTime IntMagnitudeMachine.encoding (ProductMachine.encoding finEncodingNatBool namesEncoding)
  have hr:=productSecondTotalComputableInPolyTime IntMagnitudeMachine.encoding (ProductMachine.encoding finEncodingNatBool namesEncoding)
  have hq:=MachineComposition.comp hr (productFirstTotalComputableInPolyTime finEncodingNatBool namesEncoding)
  have hn:=MachineComposition.comp hr (productSecondTotalComputableInPolyTime finEncodingNatBool namesEncoding)
  let eUSF:=ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
  let eSF:=ProductMachine.encoding finEncodingNatBool finEncodingNatBool
  have hz:=MachineComposition.comp hn (productFirstTotalComputableInPolyTime finEncodingNatBool eUSF)
  have husf:=MachineComposition.comp hn (productSecondTotalComputableInPolyTime finEncodingNatBool eUSF)
  have hu:=MachineComposition.comp husf (productFirstTotalComputableInPolyTime finEncodingNatBool eSF)
  have hsf:=MachineComposition.comp husf (productSecondTotalComputableInPolyTime finEncodingNatBool eSF)
  have hs:=MachineComposition.comp hsf (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hf:=MachineComposition.comp hsf (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have ha:=MachineComposition.comp hp PrefixEncoderMachine.IntEncoder.magnitudeComputableInPolyTime
  have hneg:=MachineComposition.comp hp PrefixEncoderMachine.IntEncoder.signComputableInPolyTime
  have hsizea:=MachineComposition.comp ha sizeComputableInPolyTime
  have hsizeq:=MachineComposition.comp hq sizeComputableInPolyTime
  have htwo:=constantEncodedComputableInPolyTime inputEncoding finEncodingNatBool 2
  have hzero:=constantEncodedComputableInPolyTime inputEncoding finEncodingNatBool 0
  have hwa:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htwo hsizea) NatDivisionMachine.mulComputableInPolyTime
  have hwq:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htwo hsizeq) NatDivisionMachine.mulComputableInPolyTime
  have hmid:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hwa) NatDivisionMachine.addComputableInPolyTime
  have hnext:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmid hwq) NatDivisionMachine.addComputableInPolyTime
  have hnumarg:=fanoutComputableInPolyTime ProductMachine.Symbol.separator ha
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz (fanoutComputableInPolyTime ProductMachine.Symbol.separator hu hf))
  have hdenarg:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hq
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hmid))
  have hnum:=MachineComposition.comp hnumarg HomogeneousAdditionChainMachine.computableInPolyTime
  have hden:=MachineComposition.comp hdenarg HomogeneousAdditionChainMachine.computableInPolyTime
  have hlastA:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz hf)) finishComputableInPolyTime
  have hlastB:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hq
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz hmid)) finishComputableInPolyTime
  have hnegative:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hlastA
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hlastB hz)
  have hpositive:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hlastA
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz hlastB)
  have hlast:=ConditionalMachine.branchComputableInPolyTime inputEncoding HomogeneousAdditionChainMachine.rowEncoding .separator hneg hnegative hpositive
  have hlastList:=MachineComposition.comp hlast (FoldMachine.singletonComputableInPolyTime HomogeneousAdditionChainMachine.rowEncoding)
  have hzeroRow:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hz (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz hz)
  have hzeroList:=MachineComposition.comp hzeroRow (FoldMachine.singletonComputableInPolyTime HomogeneousAdditionChainMachine.rowEncoding)
  have hchains:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnum hden)
    (FoldMachine.appendComputableInPolyTime HomogeneousAdditionChainMachine.rowEncoding)
  have htail:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hchains hlastList)
    (FoldMachine.appendComputableInPolyTime HomogeneousAdditionChainMachine.rowEncoding)
  have hrows:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hzeroList htail)
    (FoldMachine.appendComputableInPolyTime HomogeneousAdditionChainMachine.rowEncoding)
  have hflag:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hzero hq) NatDivisionMachine.ltComputableInPolyTime
  have hout:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hflag
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnext hrows)
  convert hout using 1
  funext data
  have hnegative : (IntMagnitudeMachine.negative data.1=true) ↔ data.1<0 := by cases data.1 <;> simp [IntMagnitudeMachine.negative]
  simp only [Function.comp_def,write,hnegative,List.singleton_append]

theorem rename_chain_shift (bits : List Bool) (v : Wire) (base z u s fresh : ℕ) :
    (chain bits v base).map (renameRow (name z u s fresh))=
      (chain bits input 0).map (renameRow (name z (name z u s fresh v) 0 (fresh+base))) := by
  simp only [chain,List.map_flatten,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_def,digitRows,List.map_cons,List.map_nil,renameRow,HomogeneousAdditionChainMachine.name_select]
  by_cases hi : i.val=0
  · simp [previous,hi,name,zero,input,aux,Nat.add_assoc]
  · have h : fresh+(base+2*i.val-1)=fresh+base+(2*i.val-1) := by omega
    simp [previous,hi,name,zero,input,aux,h,Nat.add_assoc]

theorem name_finish (n base z u s fresh : ℕ) : name z u s fresh (finish (digits n) base)=finishName n z (fresh+base) := by
  have hlen : (digits n).length=n.size:=by simp [digits,PrefixCodec.encodeNat_length]
  by_cases hn : n=0
  · subst n
    have hd : digits 0=[]:=by
      apply List.length_eq_zero.mp
      simp [digits,PrefixCodec.encodeNat_length]
    simp [finish,previous,hd,name,zero,finishName]
  · have hs : n.size≠0:=fun h => hn (Nat.size_eq_zero.mp h)
    simp only [finish,previous,hlen,if_neg hs,name,aux,finishName,if_neg hn]
    congr 1
    have hpos : 0<n.size:=Nat.pos_of_ne_zero hs
    omega

theorem write_eq_named (p : ℤ) (q z u s fresh : ℕ) :
    (write (p,(q,(z,u,s,fresh)))).2.2=named p q z u s fresh := by
  have hn : (chain (numeratorBits p) input 0).map (renameRow (name z u s fresh))=
      HomogeneousAdditionChainMachine.write (p.natAbs,(z,u,fresh)) := by
    rw [rename_chain_shift]
    simpa only [name,input,Nat.add_zero,numeratorBits] using
      (HomogeneousAdditionChainMachine.write_eq_named p.natAbs z u fresh).symm
  have hd : (chain (denominatorBits q) output (numeratorAux p)).map (renameRow (name z u s fresh))=
      HomogeneousAdditionChainMachine.write (q,(z,s,fresh+2*p.natAbs.size)) := by
    rw [rename_chain_shift]
    have hcount : numeratorAux p=2*p.natAbs.size:=by simp [numeratorAux,numeratorBits,digits,PrefixCodec.encodeNat_length]
    simpa only [name,output,hcount,denominatorBits] using
      (HomogeneousAdditionChainMachine.write_eq_named q z s (fresh+2*p.natAbs.size)).symm
  simp only [write,named,scaling,List.map_cons,List.map_append,List.map_singleton,hn,hd]
  apply congrArg (List.cons (z,z,z))
  apply congrArg (fun last => HomogeneousAdditionChainMachine.write (p.natAbs,(z,u,fresh)) ++
    HomogeneousAdditionChainMachine.write (q,(z,s,fresh+2*p.natAbs.size)) ++ [last])
  have hfn : name z u s fresh (finish (numeratorBits p) 0)=finishName p.natAbs z fresh := by
    simpa only [Nat.add_zero,numeratorBits] using name_finish p.natAbs 0 z u s fresh
  have hfd : name z u s fresh (finish (denominatorBits q) (numeratorAux p))=
      finishName q z (fresh+2*p.natAbs.size) := by
    have hc : numeratorAux p=2*p.natAbs.size:=by simp [numeratorAux,numeratorBits,digits,PrefixCodec.encodeNat_length]
    simpa only [denominatorBits,hc] using name_finish q (numeratorAux p) z u s fresh
  unfold finalRow
  split_ifs
  · change (finishName p.natAbs z fresh,finishName q z (fresh+2*p.natAbs.size),z)=
      (name z u s fresh (finish (numeratorBits p) 0),name z u s fresh (finish (denominatorBits q) (numeratorAux p)),z)
    rw [hfn,hfd]
  · change (finishName p.natAbs z fresh,z,finishName q z (fresh+2*p.natAbs.size))=
      (name z u s fresh (finish (numeratorBits p) 0),z,name z u s fresh (finish (denominatorBits q) (numeratorAux p)))
    rw [hfn,hfd]

theorem write_next (p : ℤ) (q z u s fresh : ℕ) :
    (write (p,(q,(z,u,s,fresh)))).2.1=fresh+auxiliaryCount p q := by
  simp only [write,auxiliaryCount_eq_size]
  omega

theorem write_flag (p : ℤ) (q z u s fresh : ℕ) :
    (write (p,(q,(z,u,s,fresh)))).1=true ↔ 0<q := by simp only [write,decide_eq_true_eq]

theorem write_length (p : ℤ) (q z u s fresh : ℕ) :
    (write (p,(q,(z,u,s,fresh)))).2.2.length=2*(p.natAbs.size+q.size)+2 := by
  rw [write_eq_named,named_length]

theorem write_sound (p : ℤ) (q z u s fresh : ℕ) (φ : ℕ → ℚ)
    (h : Holds φ (write (p,(q,(z,u,s,fresh)))).2.2) : φ z=0 ∧ (q : ℚ)*φ s=(p : ℚ)*φ u := by
  rw [write_eq_named] at h
  exact named_sound p q z u s fresh φ h

theorem write_complete (p : ℤ) (q z u s fresh : ℕ) (ρ : ℕ → ℚ)
    (hz : ρ z=0) (heq : (q : ℚ)*ρ s=(p : ℚ)*ρ u)
    (hzfresh : z<fresh) (hufresh : u<fresh) (hsfresh : s<fresh) :
    ∃ φ : ℕ → ℚ,
      (∀ x,x<fresh ∨ (write (p,(q,(z,u,s,fresh)))).2.1≤x → φ x=ρ x) ∧
      Holds φ (write (p,(q,(z,u,s,fresh)))).2.2 := by
  rw [write_next,write_eq_named]
  exact named_complete p q z u s fresh ρ hz heq hzfresh hufresh hsfresh

theorem write_rational_sound (p : ℤ) (q z u s fresh : ℕ) (hq : 0<q) (φ : ℕ → ℚ)
    (h : Holds φ (write (p,(q,(z,u,s,fresh)))).2.2) : φ s=((p : ℚ)/(q : ℚ))*φ u :=
  (rational_scaling_iff p q hq (φ u) (φ s)).mp
    ((scaling_exists_iff p q (φ u) (φ s)).mpr (write_sound p q z u s fresh φ h).2)

def coefficientInputEncoding := ProductMachine.encoding RawFractionMachine.encoding namesEncoding

def coefficientWrite (data : RationalCoefficient × Names) := write (data.1.numerator,(data.1.denominator,data.2))

noncomputable def coefficientComputableInPolyTime : TM2ComputableInPolyTime coefficientInputEncoding outputEncoding coefficientWrite := by
  have hc:=productFirstTotalComputableInPolyTime RawFractionMachine.encoding namesEncoding
  have hn:=productSecondTotalComputableInPolyTime RawFractionMachine.encoding namesEncoding
  have hp:=MachineComposition.comp hc RawFractionMachine.numeratorComputableInPolyTime
  have hq:=MachineComposition.comp hc RawFractionMachine.denominatorComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hq hn)) computableInPolyTime

theorem coefficient_flag (c : RationalCoefficient) (z u s fresh : ℕ) :
    (coefficientWrite (c,(z,u,s,fresh))).1=true := (write_flag _ _ _ _ _ _).mpr c.denominator_pos

theorem coefficient_sound (c : RationalCoefficient) (z u s fresh : ℕ) (φ : ℕ → ℚ)
    (h : Holds φ (coefficientWrite (c,(z,u,s,fresh))).2.2) : φ z=0 ∧ φ s=c.value*φ u :=
  ⟨(write_sound c.numerator c.denominator z u s fresh φ h).1,
    write_rational_sound c.numerator c.denominator z u s fresh c.denominator_pos φ h⟩

theorem coefficient_complete (c : RationalCoefficient) (z u s fresh : ℕ) (ρ : ℕ → ℚ)
    (hz : ρ z=0) (heq : ρ s=c.value*ρ u)
    (hzfresh : z<fresh) (hufresh : u<fresh) (hsfresh : s<fresh) :
    ∃ φ : ℕ → ℚ,
      (∀ x,x<fresh ∨ (coefficientWrite (c,(z,u,s,fresh))).2.1≤x → φ x=ρ x) ∧
      Holds φ (coefficientWrite (c,(z,u,s,fresh))).2.2 := by
  apply write_complete c.numerator c.denominator z u s fresh ρ hz _ hzfresh hufresh hsfresh
  exact (scaling_exists_iff c.numerator c.denominator (ρ u) (ρ s)).mp
    ((rational_scaling_iff c.numerator c.denominator c.denominator_pos (ρ u) (ρ s)).mpr heq)

end ImpDichotomy.Complexity.HomogeneousScalingMachine
