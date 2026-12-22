import ImpDichotomy.Complexity.HomogeneousForwardSemantics
import ImpDichotomy.Complexity.HomogeneousForwardLayout

/-!
# Literal packed valuations for the homogeneous writer

Every primary role has its source product/prefix-sum value. Disjoint
auxiliary blocks contain the exact raw numerator/denominator addition
traces. No coefficient normalization, old-variable overwrite, or default
element of the finite source domain is used.
-/

namespace ImpDichotomy.Complexity.HomogeneousForwardWitnesses

open Reduction.Homogeneous HomogeneousForwardLayout HomogeneousForwardSemantics
open HomogeneousMetadataMachine
noncomputable section

theorem coefficient_holds_of_auxiliary
    (c : RationalCoefficient) (z u s fresh : ℕ) (φ : ℕ → ℚ)
    (hz : φ z=0) (heq : φ s=c.value*φ u)
    (haux : ∀ k,k<AdditionChains.auxiliaryCount c.numerator c.denominator →
      φ (fresh+k)=AdditionChains.auxiliaryAssignment c.numerator c.denominator (φ u) (φ s) k) :
    AdditionChains.Holds φ (HomogeneousScalingMachine.coefficientWrite (c,(z,u,s,fresh))).2.2 := by
  have hscale : (c.denominator : ℚ)*φ s=(c.numerator : ℚ)*φ u :=
    (AdditionChains.scaling_exists_iff c.numerator c.denominator (φ u) (φ s)).mp
      ((AdditionChains.rational_scaling_iff c.numerator c.denominator c.denominator_pos (φ u) (φ s)).mpr heq)
  rw [HomogeneousScalingMachine.coefficientWrite,HomogeneousScalingMachine.write_eq_named]
  have hwire (v : AdditionChains.Wire)
      (hv : AdditionChains.Bounded (AdditionChains.auxiliaryCount c.numerator c.denominator) v) :
      φ (HomogeneousAdditionChainMachine.name z u s fresh v)=
        AdditionChains.assignment (φ u) (φ s)
          (AdditionChains.auxiliaryAssignment c.numerator c.denominator (φ u) (φ s)) v := by
    cases v with
    | inl b => cases b with
      | zero => exact hz
      | input => rfl
      | output => rfl
    | inr k => exact haux k hv
  intro row hrow
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hrow
  have hb := AdditionChains.scaling_bounded c.numerator c.denominator r hr
  have hh := AdditionChains.scaling_complete c.numerator c.denominator (φ u) (φ s) hscale r hr
  change φ (HomogeneousAdditionChainMachine.name z u s fresh r.1)+
    φ (HomogeneousAdditionChainMachine.name z u s fresh r.2.1)=
      φ (HomogeneousAdditionChainMachine.name z u s fresh r.2.2)
  rw [hwire _ hb.1,hwire _ hb.2.1,hwire _ hb.2.2]
  exact hh

abbrev Raw := BinaryInput.Unbounded.InputData
abbrev TermData := BinaryInput.Unbounded.TermData

def monomialValue (base : ℕ → ℚ) (term : TermData) : ℚ := (term.2.map base).prod
def termValue (base : ℕ → ℚ) (term : TermData) : ℚ := term.1.value*monomialValue base term
def termValues (raw : Raw) (base : ℕ → ℚ) : List ℚ := raw.2.2.map (termValue base)

def gateValue (raw : Raw) (base : ℕ → ℚ) (j : ℕ) : ℚ :=
  if j%2=0 then ((termValues raw base).take (j/2)).sum else (termValues raw base)[j/2]?.getD 0

def values (raw : Raw) (base : ℕ → ℚ) : Values raw where
  scale := 1
  base i := base i.val
  monomial i := monomialValue base (raw.2.2.get i)
  gates j := gateValue raw base j.val
  auxiliary j a := if hz : j.val=0 then
      AdditionChains.auxiliaryAssignment 0 1 1 0 a.val
    else
      let i : Fin raw.2.2.length := ⟨(j.val-1)/2,by
        have hj := j.isLt
        dsimp only [gateCount] at hj
        omega⟩
      let t := raw.2.2.get i
      AdditionChains.auxiliaryAssignment t.1.numerator t.1.denominator
        (monomialValue base t) (termValue base t) a.val

def valuation (raw : Raw) (base : ℕ → ℚ) : ℕ → ℚ := (values raw base).pack

theorem valuation_zero (raw : Raw) (base : ℕ → ℚ) : valuation raw base 0=0 :=
  (values raw base).pack_zero
theorem valuation_scale (raw : Raw) (base : ℕ → ℚ) : valuation raw base 1=1 :=
  (values raw base).pack_scale
theorem valuation_base (raw : Raw) (base : ℕ → ℚ) (i : Fin raw.1.length) :
    valuation raw base (2+i.val)=base i.val := (values raw base).pack_base i
theorem valuation_monomial (raw : Raw) (base : ℕ → ℚ) (i : Fin raw.2.2.length) :
    valuation raw base ((metadata raw).1+i.val)=monomialValue base (raw.2.2.get i) :=
  (values raw base).pack_monomial i

theorem valuation_even_gate (raw : Raw) (base : ℕ → ℚ) (i : ℕ) (hi : i≤raw.2.2.length) :
    valuation raw base ((metadata raw).2.1+2*i)=((termValues raw base).take i).sum := by
  have hb : 2*i<gateCount raw := by dsimp only [gateCount]; omega
  rw [valuation,(values raw base).pack_gate ⟨2*i,hb⟩]
  change gateValue raw base (2*i)=_
  have hmod : (2*i)%2=0 := by omega
  have hdiv : (2*i)/2=i := by omega
  simp only [gateValue,hmod,if_true,hdiv]

theorem valuation_odd_gate (raw : Raw) (base : ℕ → ℚ) (i : Fin raw.2.2.length) :
    valuation raw base ((metadata raw).2.1+(2*i.val+1))=termValue base (raw.2.2.get i) := by
  have hb : 2*i.val+1<gateCount raw := by have hi := i.isLt; dsimp only [gateCount]; omega
  rw [valuation,(values raw base).pack_gate ⟨2*i.val+1,hb⟩]
  change gateValue raw base (2*i.val+1)=_
  have hmod : (2*i.val+1)%2≠0 := by omega
  have hdiv : (2*i.val+1)/2=i.val := by omega
  simp only [gateValue,if_neg hmod,hdiv,termValues,List.getElem?_map,List.getElem?_eq_getElem i.isLt,
    Option.map_some,Option.getD_some,List.get_eq_getElem]

theorem valuation_source (raw : Raw) (base : ℕ → ℚ) (i : Fin raw.2.2.length) :
    valuation raw base (sourceName (raw.2.2.get i) i.val (metadata raw))=
      monomialValue base (raw.2.2.get i) := by
  unfold sourceName
  split_ifs with hconstant
  · rw [valuation_scale]
    have he : (raw.2.2.get i).2=[] := List.length_eq_zero_iff.mp hconstant
    simp only [monomialValue,he,List.map_nil,List.prod_nil]
  · exact valuation_monomial raw base i

theorem valuation_scaled (raw : Raw) (base : ℕ → ℚ) (i : Fin raw.2.2.length) :
    valuation raw base (scaledName i.val (metadata raw))=termValue base (raw.2.2.get i) := by
  have he : scaledName i.val (metadata raw)=(metadata raw).2.1+(2*i.val+1) := by
    dsimp only [scaledName,previousName]; omega
  rw [he,valuation_odd_gate]

theorem valuation_initial_aux (raw : Raw) (base : ℕ → ℚ) (a : ℕ) (ha : a<(metadata raw).2.2.2) :
    valuation raw base ((metadata raw).2.2.1+a)=AdditionChains.auxiliaryAssignment 0 1 1 0 a := by
  have hb : 0<gateCount raw := by dsimp only [gateCount]; omega
  have h := (values raw base).pack_aux ⟨0,hb⟩ ⟨a,ha⟩
  simpa only [Nat.zero_mul,Nat.add_zero,values,dif_pos rfl] using h

theorem valuation_term_aux (raw : Raw) (base : ℕ → ℚ) (i : Fin raw.2.2.length)
    (a : ℕ) (ha : a<(metadata raw).2.2.2) :
    valuation raw base (freshName i.val (metadata raw)+a)=
      AdditionChains.auxiliaryAssignment (raw.2.2.get i).1.numerator (raw.2.2.get i).1.denominator
        (monomialValue base (raw.2.2.get i)) (termValue base (raw.2.2.get i)) a := by
  have hb : 2*i.val+1<gateCount raw := by have hi := i.isLt; dsimp only [gateCount]; omega
  have hn : 2*i.val+1≠0 := by omega
  have hi : (2*i.val+1-1)/2=i.val := by omega
  have h := (values raw base).pack_aux ⟨2*i.val+1,hb⟩ ⟨a,ha⟩
  simpa only [freshName,values,dif_neg hn,hi] using h

theorem valuation_initial_holds (raw : Raw) (base : ℕ → ℚ) :
    AdditionChains.Holds (valuation raw base) (initialRows raw) := by
  have hzeroGate : valuation raw base (metadata raw).2.1=0 := by
    simpa only [Nat.mul_zero,Nat.add_zero,List.take_zero,List.sum_nil] using
      valuation_even_gate raw base 0 (Nat.zero_le _)
  apply coefficient_holds_of_auxiliary
  · exact valuation_zero raw base
  · rw [hzeroGate,valuation_scale]
    simp only [RationalCoefficient.rawZero,RationalCoefficient.value,
      Int.cast_zero,zero_div,zero_mul]
  · intro a ha
    rw [valuation_scale,hzeroGate]
    apply valuation_initial_aux
    have hc : AdditionChains.auxiliaryCount 0 1=2 := by
      rw [AdditionChains.auxiliaryCount_eq_size]
      norm_num
    change a<AdditionChains.auxiliaryCount 0 1 at ha
    rw [hc] at ha
    change a<(HomogeneousDeclarationMachine.capacityUnits raw.2.2).length
    rw [HomogeneousDeclarationMachine.capacity_length]
    omega

theorem valuation_scaling_holds (raw : Raw) (base : ℕ → ℚ) (i : Fin raw.2.2.length) :
    AdditionChains.Holds (valuation raw base) (coefficientRows (raw.2.2.get i) i.val (metadata raw)) := by
  apply coefficient_holds_of_auxiliary
  · exact valuation_zero raw base
  · rw [valuation_scaled,valuation_source]
    rfl
  · intro a ha
    rw [valuation_source,valuation_scaled]
    apply valuation_term_aux
    exact ha.trans (HomogeneousDeclarationMachine.capacity_covers raw.2.2 _ (List.get_mem _ i))

theorem valuation_addition (raw : Raw) (base : ℕ → ℚ) (i : Fin raw.2.2.length) :
    valuation raw base (previousName i.val (metadata raw))+
      valuation raw base (scaledName i.val (metadata raw))=
      valuation raw base (nextName i.val (metadata raw)) := by
  have he : nextName i.val (metadata raw)=(metadata raw).2.1+2*(i.val+1) := by
    dsimp only [nextName,previousName]; omega
  rw [he,valuation_scaled,valuation_even_gate raw base (i.val+1) i.isLt]
  change valuation raw base ((metadata raw).2.1+2*i.val)+_=_
  rw [valuation_even_gate raw base i.val i.isLt.le]
  have hlen : i.val<(termValues raw base).length := by simpa only [termValues,List.length_map] using i.isLt
  rw [List.take_succ_eq_append_getElem hlen,List.sum_append,List.sum_singleton]
  simp only [termValues,List.getElem_map,List.get_eq_getElem]

end
end ImpDichotomy.Complexity.HomogeneousForwardWitnesses
