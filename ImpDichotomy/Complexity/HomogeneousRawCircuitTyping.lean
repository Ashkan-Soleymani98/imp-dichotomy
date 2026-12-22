import ImpDichotomy.Complexity.HomogeneousCircuitCodec

/-! # Raw backwards references give an actual typed acyclic circuit

Unreduced scalar records are interpreted by their rational values. Their
actual normalized vector step agrees with the typed gate, so no canonical-
coefficient syntax premise is needed.
-/

namespace ImpDichotomy.Complexity.HomogeneousExpansionMachine

open Reduction.Homogeneous HomogeneousCircuitMachine

def ReferenceBounds (m : ℕ) (g : RawGate) : Prop :=
  g.2.2.1< m ∧ (g.1=0 → g.2.2.2< m)

def Backwards (m : ℕ) (gates : List RawGate) : Prop :=
  ∀ i : Fin gates.length,ReferenceBounds (m+i.val) (gates.get i)

def boundedReference {m n : ℕ} (i : ℕ) (h : i< m+n) : Fin m ⊕ Fin n :=
  if hi : i< m then .inl ⟨i,hi⟩ else .inr ⟨i-m,by omega⟩

@[simp] theorem reference_boundedReference {m n : ℕ} (i : ℕ) (h : i< m+n) :
    reference (boundedReference i h)=i := by
  unfold boundedReference reference
  split_ifs with hi
  · rfl
  · dsimp only [Sum.elim_inr]
    omega

def typedGate {m n : ℕ} (g : RawGate) (h : ReferenceBounds (m+n) g) : CircuitGate (Fin m ⊕ Fin n) :=
  if ht : g.1=0 then .add (boundedReference g.2.2.1 h.1) (boundedReference g.2.2.2 (h.2 ht))
    else .scale g.2.1.value (boundedReference g.2.2.1 h.1)

theorem scale_value_congr (row : Row) (a b : RationalCoefficient) (h : a.value=b.value) :
    RationalRowMachine.scale (row,a)=RationalRowMachine.scale (row,b) := by
  unfold RationalRowMachine.scale
  apply List.map_congr_left
  intro c hc
  simp only [NormalizedFractionMachine.mul,NormalizedFractionMachine.normalize,RationalCoefficient.value_rawMul,h]

theorem evaluate_typedGate {m n : ℕ} (g : RawGate) (h : ReferenceBounds (m+n) g) (rows : List Row) :
    evaluateGate (prepareGate g,rows)=evaluateGate (encodeGate (typedGate g h),rows) := by
  by_cases ht : g.1=0
  · rw [typedGate,dif_pos ht]
    simp only [prepareGate,ht,decide_true,Bool.not_true,evaluateGate,Bool.false_eq_true,↓reduceIte,
      encodeGate,firstRow,secondRow,reference_boundedReference]
  · rw [typedGate,dif_neg ht]
    simp only [prepareGate,ht,decide_false,Bool.not_false,evaluateGate,↓reduceIte,encodeGate,
      firstRow,reference_boundedReference]
    apply scale_value_congr
    simp only [RationalCoefficient.value_ofRat]

theorem backwards_prefix {m : ℕ} {gates : List RawGate} {g : RawGate} (h : Backwards m (gates++[g])) :
    Backwards m gates := by
  intro i
  have hi : i.val<(gates++[g]).length := by simp only [List.length_append,List.length_singleton]; omega
  have hb:=h ⟨i.val,hi⟩
  simpa only [List.get_eq_getElem,List.getElem_append_left i.isLt] using hb

theorem backwards_last {m : ℕ} {gates : List RawGate} {g : RawGate} (h : Backwards m (gates++[g])) :
    ReferenceBounds (m+gates.length) g := by
  have hi : gates.length<(gates++[g]).length := by simp only [List.length_append,List.length_singleton]; omega
  have hb:=h ⟨gates.length,hi⟩
  simpa only [List.get_eq_getElem,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero] using hb

theorem canonicalRows_run_cast {m a b w : ℕ} (he : a=b) (C : Circuit (Fin m) a)
    (input : Fin m → Fin w → ℚ) :
    canonicalRows ((he ▸ C).run input)=canonicalRows (C.run input) := by
  cases he
  rfl

theorem exists_typedCircuit (m : ℕ) (gates : List RawGate) (h : Backwards m gates) :
    ∃ C : Circuit (Fin m) gates.length,∀ (w : ℕ) (input : Fin m → Fin w → ℚ),
      run (gates.map prepareGate) (canonicalRows input)=canonicalRows input++canonicalRows (C.run input) := by
  induction gates using List.reverseRecOn with
  | nil =>
    refine ⟨.empty,?_⟩
    intro w input
    simp only [List.map_nil,run,FoldMachine.fold_nil,Circuit.run,canonicalRows,List.ofFn_zero,List.append_nil]
  | @append_singleton gates g ih =>
    obtain ⟨C,hC⟩:=ih (backwards_prefix h)
    have hg:=backwards_last h
    let next : Circuit (Fin m) (gates.length+1) := .append C (typedGate g hg)
    have he : (gates++[g]).length=gates.length+1 := by simp only [List.length_append,List.length_singleton]
    refine ⟨he.symm ▸ next,?_⟩
    intro w input
    have hn : run ((gates++[g]).map prepareGate) (canonicalRows input)=canonicalRows input++canonicalRows (next.run input) := by
      rw [List.map_append,List.map_singleton,run,FoldMachine.fold_append]
      change step (prepareGate g,run (gates.map prepareGate) (canonicalRows input))=_
      rw [hC,step,evaluate_typedGate,evaluateGate_canonical]
      dsimp only [next,Circuit.run]
      rw [canonicalRows_snoc,List.append_assoc]
    rw [canonicalRows_run_cast]
    exact hn

theorem exists_typed_output (m : ℕ) (gates : List RawGate) (h : Backwards m gates) :
    ∃ C : Circuit (Fin m) gates.length,∀ (w : ℕ) (input : Fin m → Fin w → ℚ) (i : ℕ) (hi : i < m+gates.length),
      output ((gates.map prepareGate,canonicalRows input),i)=
        RationalRowMachine.canonicalRow (C.output (boundedReference i hi) input) := by
  obtain ⟨C,hC⟩:=exists_typedCircuit m gates h
  refine ⟨C,?_⟩
  intro w input i hi
  rw [output,hC]
  have ht:=lookup_reference input (C.run input) (boundedReference i hi)
  simpa only [reference_boundedReference,Circuit.output] using ht

end ImpDichotomy.Complexity.HomogeneousExpansionMachine
