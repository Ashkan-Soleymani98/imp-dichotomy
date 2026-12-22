import ImpDichotomy.Complexity.MachineScopedPalette

/-! # All-array sanitation and represented-instance invariance of palette coding -/

namespace ImpDichotomy.Complexity.ScopedPaletteMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

omit [Fintype D] [DecidableEq D] in
theorem normalize_nodup (xs : List ℕ) : (FiniteSupportMachine.normalize xs).Nodup :=
  (List.perm_insertionSort (·≤·) xs.dedup).nodup_iff.mpr (List.nodup_dedup xs)

omit [Fintype D] [DecidableEq D] in
theorem index_lt_of_mem (xs : List ℕ) (hn : xs.Nodup) (x : ℕ) (hx : x∈xs) : index (x,xs)<xs.length := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hx
  rw [index,←hi,ListIndexOfMachine.indexOf_get xs hn i]
  exact i.isLt

theorem constraint_valid (c : ScopedTableMachine.ConstraintData (D := D)) (vars : List ℕ) (hvars : vars.Nodup) :
    BinaryInput.Unbounded.ConstraintValid (RelationPaletteMachine.language D R) vars.length (constraint (R := R) (c,vars)) := by
  apply (InputValidationMachine.constraintCheck_eq_true_iff (RelationPaletteMachine.language D R)
    (constraint (R := R) (c,vars),vars.length)).mp
  rw [constraint]
  split_ifs with hvalid
  · simp only [valid,Bool.and_eq_true] at hvalid
    obtain ⟨hmatch,hsub⟩:=hvalid
    obtain ⟨harity,_⟩:=(RelationPaletteMachine.tableMatches_eq_true _ _).mp hmatch
    rw [InputValidationMachine.constraintCheck,Bool.and_eq_true,InputValidationMachine.nameArityCheck_eq_true_iff,
      TermValidationMachine.boundsCheck_eq_true_iff]
    refine ⟨⟨RelationPaletteMachine.enumeration (RelationPaletteMachine.classify c),rfl,?_⟩,?_⟩
    · simp only [candidate,renumber,List.length_map,RelationPaletteMachine.language,Equiv.symm_apply_apply]
      exact harity.symm
    · intro i hi
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hi
      exact index_lt_of_mem vars hvars x ((ListMembershipMachine.subset_eq_true _ _).mp hsub x hx)
  · rw [InputValidationMachine.constraintCheck,Bool.and_eq_true,InputValidationMachine.nameArityCheck_eq_true_iff,
      TermValidationMachine.boundsCheck_eq_true_iff]
    refine ⟨⟨RelationPaletteMachine.enumeration RelationPaletteMachine.fallback,rfl,?_⟩,by simp⟩
    simp only [RelationPaletteMachine.language,Equiv.symm_apply_apply,RelationPaletteMachine.fallback,List.length_nil]

theorem ordinary_domains_length (raw : ScopedInstanceMachine.Data (D := D)) :
    (ordinary (R := R) raw).2.length=(activeIndices raw).length := List.length_map _

theorem ordinary_valid (raw : ScopedInstanceMachine.Data (D := D)) :
    ∀c∈(ordinary (R := R) raw).1,
      BinaryInput.Unbounded.ConstraintValid (RelationPaletteMachine.language D R) (ordinary (R := R) raw).2.length c := by
  intro c hc
  obtain ⟨source,_,rfl⟩:=List.mem_map.mp hc
  rw [ordinary_domains_length]
  exact constraint_valid source _ (normalize_nodup raw.1)

omit [Fintype D] [DecidableEq D] in
theorem normalize_scopeData (S : Finset (Fin n)) :
    FiniteSupportMachine.normalize (ScopedTableMachine.scopeData S)=ScopedTableMachine.scopeData S := by
  rw [FiniteSupportMachine.normalize_eq_sort]
  have hset : (ScopedTableMachine.scopeData S).toFinset=S.image Fin.val := by
    ext x
    simp only [List.mem_toFinset,PartitionAssignedVariablesMachine.mem_scopeData,Finset.mem_image]
  rw [hset,PartitionAssignedVariablesMachine.scopeData_eq_natSort]

omit [Fintype D] [DecidableEq D] in
theorem activeIndices_represents (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) : activeIndices raw=ScopedTableMachine.scopeData P.vars := by
  rw [activeIndices,hraw.1,normalize_scopeData]

omit [Fintype D] [DecidableEq D] in
theorem scopeData_nodup (S : Finset (Fin n)) : (ScopedTableMachine.scopeData S).Nodup := by
  apply (finiteScopeEnumeration_nodup S).map
  intro x y h
  exact Subtype.ext (Fin.ext h)

omit [Fintype D] [DecidableEq D] in
theorem scopeData_index (S : Finset (Fin n)) (x : S) :
    index (x.val.val,ScopedTableMachine.scopeData S)=(finiteScopeIndex S x).val := by
  let i : Fin (ScopedTableMachine.scopeData S).length :=
    ⟨(finiteScopeIndex S x).val,by simpa only [ScopedTableMachine.scopeData,List.length_map,finiteScopeEnumeration_length] using (finiteScopeIndex S x).isLt⟩
  have hi : (ScopedTableMachine.scopeData S).get i=x.val.val := by
    simp only [ScopedTableMachine.scopeData,List.get_eq_getElem,List.getElem_map]
    change ((finiteScopeIndex S).symm (finiteScopeIndex S x)).val.val=x.val.val
    rw [Equiv.symm_apply_apply]
  rw [index,←hi,ListIndexOfMachine.indexOf_get _ (scopeData_nodup S) i]

theorem constraint_valid_of_represents (P : CSP.ScopedInstance (Fin n) D) (c : CSP.ScopedConstraint (Fin n) D)
    (hc : c∈P.constraints) (hcard : c.scope.card≤R) (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) : valid (R := R) (raw,ScopedTableMachine.scopeData P.vars)=true := by
  rw [valid,RelationPaletteMachine.classify_represents c hcard raw hraw,Bool.and_eq_true]
  refine ⟨RelationPaletteMachine.tableMatches_template c hcard raw hraw,?_⟩
  apply (ListMembershipMachine.subset_eq_true _ _).mpr
  intro i hi
  rw [hraw.1] at hi
  obtain ⟨x,hx,rfl⟩:=(PartitionAssignedVariablesMachine.mem_scopeData c.scope i).mp hi
  exact (PartitionAssignedVariablesMachine.mem_scopeData P.vars x.val).mpr ⟨x,P.scopes_subset c hc hx,rfl⟩

theorem constraint_eq_of_represents (P : CSP.ScopedInstance (Fin n) D) (c : CSP.ScopedConstraint (Fin n) D)
    (hc : c∈P.constraints) (hcard : c.scope.card≤R) (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) :
    constraint (R := R) (raw,ScopedTableMachine.scopeData P.vars)=
      ((RelationPaletteMachine.enumeration (RelationPaletteMachine.template c hcard)).val,
        renumber (ScopedTableMachine.scopeData c.scope,ScopedTableMachine.scopeData P.vars)) := by
  rw [constraint,constraint_valid_of_represents P c hc hcard raw hraw,if_pos rfl]
  simp only [candidate,RelationPaletteMachine.name,RelationPaletteMachine.classify_represents c hcard raw hraw,hraw.1]

theorem ordinary_eq_canonical (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (hcard : ∀c∈P.constraints,c.scope.card≤R) :
    ordinary (R := R) raw=ordinary (R := R) (ScopedInstanceMachine.canonical P) := by
  have hvars := activeIndices_represents P raw hraw
  have hcanon := activeIndices_represents P (ScopedInstanceMachine.canonical P) (ScopedInstanceMachine.canonical_represents P)
  apply Prod.ext
  · change (raw.2.2.map (fun c => constraint (R := R) (c,activeIndices raw)))=
      ((P.constraints.map ScopedTableMachine.eraseConstraint).map
        (fun c => constraint (R := R) (c,activeIndices (ScopedInstanceMachine.canonical P))))
    rw [hvars,hcanon,List.map_map]
    apply List.ext_get (by simpa only [List.length_map] using hraw.2.2.length_eq.symm)
    intro i hi hj
    simp only [List.get_eq_getElem,List.getElem_map]
    let c := P.constraints.get ⟨i,by simpa only [List.length_map] using hj⟩
    have hc : c∈P.constraints := List.get_mem _ _
    have hr := hraw.2.2.get (by simpa only [List.length_map] using hj) (by simpa only [List.length_map] using hi)
    change constraint (R := R) (raw.2.2.get ⟨i,by simpa only [List.length_map] using hi⟩,ScopedTableMachine.scopeData P.vars)=
      constraint (R := R) (ScopedTableMachine.eraseConstraint c,ScopedTableMachine.scopeData P.vars)
    rw [constraint_eq_of_represents P c hc (hcard c hc) _ hr,
      constraint_eq_of_represents P c hc (hcard c hc) _ (ScopedTableMachine.eraseConstraint_represents c)]
  · change (activeIndices raw).map (fun i => domainAt (i,raw.2.1))=
      (activeIndices (ScopedInstanceMachine.canonical P)).map (fun i => domainAt (i,List.ofFn P.domains))
    rw [hvars,hcanon,hraw.2.1]

def numberedDomains (P : CSP.ScopedInstance (Fin n) D) : CSP.Domains (Fin P.vars.card) D :=
  fun i => P.domains ((finiteScopeIndex P.vars).symm i).val

theorem ordinary_domains_represents (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) : (ordinary (R := R) raw).2=List.ofFn (numberedDomains P) := by
  change (activeIndices raw).map (fun i => domainAt (i,raw.2.1))=_
  rw [activeIndices_represents P raw hraw,hraw.2.1]
  unfold ScopedTableMachine.scopeData
  simp only [List.map_map,Function.comp_def,domainAt,DomainTableMachine.lookup_ofFn]
  exact (RelationPaletteMachine.tupleData_eq_ofFn P.vars (fun x => P.domains x.val)).symm

end ImpDichotomy.Complexity.ScopedPaletteMachine
