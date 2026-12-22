import ImpDichotomy.Complexity.MachineScopedReductionStep

/-! # All-array constant retained-state size for combined preprocessing

These bounds do not assume semantic well-formedness, compatible tables or
correctness of the smaller-instance answers. Domain subsets occupy single
letters, and every stage retains exactly the original active-label and
constraint words and the original number of ambient domain slots.
-/

namespace ImpDichotomy.Complexity.ScopedReductionStepMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {R k m : ℕ}

def SameShape (before after : ScopedInstanceMachine.Data (D := D)) : Prop :=
  after.1=before.1 ∧ after.2.2=before.2.2 ∧ after.2.1.length=before.2.1.length

theorem SameShape.refl (raw : ScopedInstanceMachine.Data (D := D)) : SameShape raw raw := ⟨rfl,rfl,rfl⟩

theorem SameShape.trans {a b c : ScopedInstanceMachine.Data (D := D)}
    (hab : SameShape a b) (hbc : SameShape b c) : SameShape a c :=
  ⟨hbc.1.trans hab.1,hbc.2.1.trans hab.2.1,hbc.2.2.trans hab.2.2⟩

theorem update_shape (raw : ScopedInstanceMachine.Data (D := D)) (updateData : ScopedDomainUpdateMachine.Update (D := D)) :
    SameShape raw (ScopedDomainUpdateMachine.update (raw,updateData)) := by
  refine ⟨rfl,rfl,?_⟩
  have h := RationalRowMachine.mapFrom_ofFn ScopedDomainUpdateMachine.entry updateData 0 raw.2.1.length raw.2.1.get
  rw [List.ofFn_get] at h
  change (IndexedContextMapMachine.mapFrom ScopedDomainUpdateMachine.entry updateData 0 raw.2.1).length=_
  rw [h,List.length_ofFn]

theorem normalize_shape (raw : ScopedInstanceMachine.Data (D := D)) :
    SameShape raw (ScopedArcNormalizationMachine.normalize (R := R) raw).2.1 :=
  ⟨rfl,rfl,ScopedDomainRestoreMachine.restore_domain_length _⟩

theorem finish_shape (raw : ScopedInstanceMachine.Data (D := D)) (output : CycleConsistencyMachine.Result (D := D)) :
    SameShape raw (finish (raw,output)).2.2 := by
  unfold finish
  split_ifs
  · exact SameShape.refl _
  · exact update_shape _ _
  · exact SameShape.refl _

theorem afterCycle_shape (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    SameShape raw (afterCycle (R := R) domain w solve raw).2.2 := by
  dsimp only [afterCycle]
  split <;> exact finish_shape _ _

theorem step_shape (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    SameShape raw (step (R := R) domain w solve raw).2.2 := by
  dsimp only [step]
  split
  · exact normalize_shape _
  · exact (normalize_shape raw).trans (afterCycle_shape domain w solve _)

theorem SameShape.encoding_length {before after : ScopedInstanceMachine.Data (D := D)} (h : SameShape before after) :
    ((ScopedInstanceMachine.encoding (D := D)).encode after).length=
      ((ScopedInstanceMachine.encoding (D := D)).encode before).length := by
  simp only [ScopedInstanceMachine.encoding,IrreducibilityQueryMachine.encoding,ProductMachine.encoding_length,
    DomainTableMachine.encoding_length]
  rw [h.1,h.2.1,h.2.2]

theorem result_encoding_length (output : Result (D := D)) :
    ((resultEncoding (D := D)).encode output).length=((ScopedInstanceMachine.encoding (D := D)).encode output.2.2).length+4 := by
  simp only [resultEncoding,ProductMachine.encoding_length]
  change 1+(1+_+1)+1=_
  omega

theorem step_encoding_length (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    ((resultEncoding (D := D)).encode (step (R := R) domain w solve raw)).length=
      ((ScopedInstanceMachine.encoding (D := D)).encode raw).length+4 := by
  rw [result_encoding_length,(step_shape domain w solve raw).encoding_length]

end ImpDichotomy.Complexity.ScopedReductionStepMachine
