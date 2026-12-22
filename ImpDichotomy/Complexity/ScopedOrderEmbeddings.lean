import ImpDichotomy.Complexity.ScopedPaletteCorrectness

/-! # Ordered local positions preserve literal global scope words -/

namespace ImpDichotomy.Complexity

open Algorithm

variable {n k : ℕ}

def scopeOrderEmbedding (S : Finset (Fin n)) : Fin S.card↪oFin n := S.orderEmbOfFin rfl

theorem scopeOrderEmbedding_eq (S : Finset (Fin n)) (i : Fin S.card) :
    scopeOrderEmbedding S i=((finiteScopeIndex S).symm i).val := by
  rw [scopeOrderEmbedding,Finset.orderEmbOfFin_apply]
  change _=((finiteScopeEnumeration S).get
    ⟨i.val,by rw [finiteScopeEnumeration_length]; exact i.isLt⟩).val
  simp only [finiteScopeEnumeration,List.get_eq_getElem,List.getElem_map,List.getElem_attach,Fin.getElem_fin]

noncomputable def mapScopeEquiv (e : Fin k↪oFin n) (S : Finset (Fin k)) : S≃(S.map e.toEmbedding) :=
  Equiv.ofBijective (fun i => ⟨e i.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)),by
      intro j
      obtain ⟨i,hi,hij⟩ := Finset.mem_map.mp j.property
      exact ⟨⟨i,hi⟩,Subtype.ext hij⟩⟩

theorem enumeration_map_val (S : Finset (Fin n)) :
    (finiteScopeEnumeration S).map Subtype.val=S.sort (·≤·) := by
  unfold finiteScopeEnumeration
  simp only [List.map_map,Function.comp_def]
  simpa only [List.map_id_fun',id_eq] using (List.attach_map_val (f := fun x : Fin n => x) (l := S.sort (·≤·)))

theorem enumeration_map_orderEmbedding (e : Fin k↪oFin n) (S : Finset (Fin k)) :
    (finiteScopeEnumeration S).map (mapScopeEquiv e S)=finiteScopeEnumeration (S.map e.toEmbedding) := by
  apply (List.map_inj_right (f := Subtype.val) (fun _ _ => Subtype.ext)).mp
  rw [List.map_map,enumeration_map_val]
  change (finiteScopeEnumeration S).map (fun i => e i.val)=_
  rw [show (fun i : S => e i.val)=e ∘ Subtype.val from rfl]
  rw [←List.map_map,enumeration_map_val]
  exact Finset.map_sort (·≤·) (·≤·) e.toEmbedding S (fun _ _ _ _ => e.le_iff_le.symm)

def liftScopeName (e : Fin k↪oFin n) (i : ℕ) : ℕ :=
  if hi : i<k then (e ⟨i,hi⟩).val else 0

theorem scopeData_map_orderEmbedding (e : Fin k↪oFin n) (S : Finset (Fin k)) :
    (ScopedTableMachine.scopeData S).map (liftScopeName e)=
      ScopedTableMachine.scopeData (S.map e.toEmbedding) := by
  rw [PartitionAssignedVariablesMachine.scopeData_eq_sorted,
    PartitionAssignedVariablesMachine.scopeData_eq_sorted]
  have hsort := Finset.map_sort (·≤·) (·≤·) e.toEmbedding S
    (fun _ _ _ _ => e.le_iff_le.symm)
  rw [←hsort,List.map_map,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,liftScopeName,dif_pos i.isLt]
  cases i
  rfl

theorem scopeData_eq_ofFn_embedding (S : Finset (Fin n)) :
    ScopedTableMachine.scopeData S=List.ofFn (fun i => (scopeOrderEmbedding S i).val) := by
  have h := RelationPaletteMachine.tupleData_eq_ofFn S (fun q => q.val.val)
  have hf : (fun i : Fin S.card => ((finiteScopeIndex S).symm i).val.val)=
      (fun i => (scopeOrderEmbedding S i).val) :=
    funext (fun i => congrArg Fin.val (scopeOrderEmbedding_eq S i).symm)
  simpa only [hf] using h.symm

end ImpDichotomy.Complexity
