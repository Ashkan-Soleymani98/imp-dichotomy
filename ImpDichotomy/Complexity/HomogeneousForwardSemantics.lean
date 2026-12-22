import ImpDichotomy.Complexity.MachineHomogeneousForward
import ImpDichotomy.Complexity.HomogeneousTableSemantics

/-! # Literal constraint-part semantics and the accumulator invariant

All statements refer to the actual raw writer. Coefficients are used through
their exact rational value, so no normalization of numerator/denominator is
silently assumed.
-/

namespace ImpDichotomy.Complexity.HomogeneousForwardSemantics

open Reduction.Homogeneous
noncomputable section

abbrev Raw := BinaryInput.Unbounded.InputData
abbrev TermData := BinaryInput.Unbounded.TermData
abbrev Info := HomogeneousMetadataMachine.Data

def monoName (i : ℕ) (info : Info) : ℕ:=info.1+i
def previousName (i : ℕ) (info : Info) : ℕ:=info.2.1+2*i
def scaledName (i : ℕ) (info : Info) : ℕ:=previousName i info+1
def nextName (i : ℕ) (info : Info) : ℕ:=previousName i info+2
def freshName (i : ℕ) (info : Info) : ℕ:=info.2.2.1+(2*i+1)*info.2.2.2
def sourceName (t : TermData) (i : ℕ) (info : Info) : ℕ:=if t.2.length=0 then 1 else monoName i info

def coefficientRows (t : TermData) (i : ℕ) (info : Info) :=
  (HomogeneousScalingMachine.coefficientWrite (t.1,(0,sourceName t i info,scaledName i info,freshName i info))).2.2

def initialRows (raw : Raw) :=
  (HomogeneousScalingMachine.coefficientWrite (RationalCoefficient.rawZero,
    (0,1,(HomogeneousMetadataMachine.metadata raw).2.1,(HomogeneousMetadataMachine.metadata raw).2.2.1))).2.2

variable {D : Type} [Fintype D]

structure EntrySatisfies (Γ : Language D) (d : ℕ) (label : D → ℚ) (φ : ℕ → ℚ) (t : TermData) (i : ℕ) (info : Info) : Prop where
  monomial : ∀ c∈HomogeneousTableMachine.monomial Γ d (HomogeneousMonomialMachine.describe d t.2,monoName i info),
    NumberedRational.Holds (fixedLanguage Γ d label) φ c
  scaling : AdditionChains.Holds φ (coefficientRows t i info)
  addition : φ (previousName i info)+φ (scaledName i info)=φ (nextName i info)

theorem entry_iff (Γ : Language D) (d : ℕ) (label : D → ℚ) (φ : ℕ → ℚ) (t : TermData) (i : ℕ) (info : Info) :
    (∀ c∈HomogeneousTermMachine.entry Γ d (t,(i,info)),NumberedRational.Holds (fixedLanguage Γ d label) φ c) ↔
      EntrySatisfies Γ d label φ t i info := by
  simp only [HomogeneousTermMachine.entry,List.forall_mem_append,List.forall_mem_singleton,
    HomogeneousTableMachine.holds_additions,HomogeneousTableMachine.holds_addition,AdditionChains.Row.Holds]
  constructor
  · rintro ⟨⟨hm,hs⟩,ha⟩
    exact ⟨hm,hs,ha⟩
  · rintro ⟨hm,hs,ha⟩
    exact ⟨⟨hm,hs⟩,ha⟩

structure Satisfies (Γ : Language D) (d : ℕ) (label : D → ℚ) (raw : Raw) (φ : ℕ → ℚ) : Prop where
  domains : ∀ c∈HomogeneousMetadataMachine.domains Γ d raw.1,NumberedRational.Holds (fixedLanguage Γ d label) φ c
  original : ∀ c∈raw.2.1,NumberedRational.Holds (fixedLanguage Γ d label) φ (HomogeneousTableMachine.original Γ d c)
  initial : AdditionChains.Holds φ (initialRows raw)
  terms : ∀ i : Fin raw.2.2.length,EntrySatisfies Γ d label φ (raw.2.2.get i) i.val (HomogeneousMetadataMachine.metadata raw)
  final : φ ((HomogeneousMetadataMachine.metadata raw).2.1+2*raw.2.2.length)≠0

theorem satisfies_iff (Γ : Language D) (d : ℕ) (label : D → ℚ) (raw : Raw) (φ : ℕ → ℚ) :
    φ∈NumberedRational.Solutions (fixedLanguage Γ d label) (HomogeneousForwardMachine.write Γ d raw) ↔
      Satisfies Γ d label raw φ := by
  have hm:=RationalRowMachine.mapFrom_ofFn (HomogeneousTermMachine.entry Γ d) (HomogeneousMetadataMachine.metadata raw)
    0 raw.2.2.length raw.2.2.get
  rw [List.ofFn_get] at hm
  change (∀ c∈HomogeneousForwardMachine.constraints Γ d raw,NumberedRational.Holds (fixedLanguage Γ d label) φ c) ↔ _
  simp only [HomogeneousForwardMachine.constraints,List.forall_mem_append,List.forall_mem_map,
    HomogeneousForwardMachine.initial,HomogeneousTableMachine.holds_additions,
    HomogeneousTermMachine.write,hm,List.forall_mem_flatten,List.forall_mem_ofFn_iff,Nat.zero_add,entry_iff,
    HomogeneousForwardMachine.final,List.forall_mem_singleton,HomogeneousTableMachine.holds_nonzero]
  constructor
  · rintro ⟨⟨⟨⟨hd,hc⟩,hi⟩,ht⟩,hf⟩
    exact ⟨hd,hc,hi,ht,hf⟩
  · rintro ⟨hd,hc,hi,ht,hf⟩
    exact ⟨⟨⟨⟨hd,hc⟩,hi⟩,ht⟩,hf⟩

def summands (raw : Raw) (φ : ℕ → ℚ) : List ℚ :=
  List.ofFn (fun i : Fin raw.2.2.length => (raw.2.2.get i).1.value*φ (sourceName (raw.2.2.get i) i.val (HomogeneousMetadataMachine.metadata raw)))

theorem Satisfies.zero_value {Γ : Language D} {d : ℕ} {label : D → ℚ} {raw : Raw} {φ : ℕ → ℚ}
    (h : Satisfies Γ d label raw φ) : φ 0=0 :=
  (HomogeneousScalingMachine.coefficient_sound _ _ _ _ _ φ h.initial).1

theorem Satisfies.initial_value {Γ : Language D} {d : ℕ} {label : D → ℚ} {raw : Raw} {φ : ℕ → ℚ}
    (h : Satisfies Γ d label raw φ) : φ (HomogeneousMetadataMachine.metadata raw).2.1=0 := by
  have hh:=(HomogeneousScalingMachine.coefficient_sound _ _ _ _ _ φ h.initial).2
  simpa only [RationalCoefficient.rawZero,RationalCoefficient.value,Int.cast_zero,zero_div,zero_mul] using hh

theorem Satisfies.accumulator {Γ : Language D} {d : ℕ} {label : D → ℚ} {raw : Raw} {φ : ℕ → ℚ}
    (h : Satisfies Γ d label raw φ) (k : ℕ) (hk : k≤raw.2.2.length) :
    φ ((HomogeneousMetadataMachine.metadata raw).2.1+2*k)=((summands raw φ).take k).sum := by
  induction k with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,List.take_zero,List.sum_nil] using h.initial_value
  | succ k ih =>
    have hlt : k<raw.2.2.length:=by omega
    let i : Fin raw.2.2.length:=⟨k,hlt⟩
    have ht:=h.terms i
    have hs:=(HomogeneousScalingMachine.coefficient_sound _ _ _ _ _ φ ht.scaling).2
    have hprev:=ih (by omega)
    have hitem : k<(summands raw φ).length:=by simpa only [summands,List.length_ofFn] using hlt
    have hlast : (summands raw φ)[k]'hitem=(raw.2.2.get i).1.value*φ (sourceName (raw.2.2.get i) k (HomogeneousMetadataMachine.metadata raw)) := by
      simp only [summands,List.getElem_ofFn]
      rfl
    have htake:=List.take_succ_eq_append_getElem (show k<(summands raw φ).length by simpa only [summands,List.length_ofFn] using hlt)
    rw [htake,List.sum_append,List.sum_singleton,hlast]
    have he : (HomogeneousMetadataMachine.metadata raw).2.1+2*(k+1)=nextName k (HomogeneousMetadataMachine.metadata raw) := by dsimp [nextName,previousName];omega
    rw [he,←ht.addition,hs]
    exact congrArg (fun x => x+(raw.2.2.get i).1.value*φ (sourceName (raw.2.2.get i) k (HomogeneousMetadataMachine.metadata raw))) hprev

theorem Satisfies.final_eq_sum {Γ : Language D} {d : ℕ} {label : D → ℚ} {raw : Raw} {φ : ℕ → ℚ}
    (h : Satisfies Γ d label raw φ) :
    φ ((HomogeneousMetadataMachine.metadata raw).2.1+2*raw.2.2.length)=(summands raw φ).sum := by
  have hh:=h.accumulator raw.2.2.length le_rfl
  rw [List.take_of_length_le (by simp [summands])] at hh
  exact hh

theorem Satisfies.sum_nonzero {Γ : Language D} {d : ℕ} {label : D → ℚ} {raw : Raw} {φ : ℕ → ℚ}
    (h : Satisfies Γ d label raw φ) : (summands raw φ).sum≠0 := by rw [←h.final_eq_sum];exact h.final

end
end ImpDichotomy.Complexity.HomogeneousForwardSemantics
