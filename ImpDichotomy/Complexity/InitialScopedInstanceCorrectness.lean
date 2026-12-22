import ImpDichotomy.Complexity.MachineInitialScopedInstance

/-! # Exact original-instance semantics of the initial scoped-table writer -/

namespace ImpDichotomy.Complexity.InitialScopedInstanceMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {Γ : Language D} {n : ℕ}

def scopeWord (c : Constraint Γ (Fin n)) : List ℕ := List.ofFn (fun i => (c.scope i).val)

def pullTuple (c : Constraint Γ (Fin n)) (a : CSP.originalScope c → D) : Fin (Γ.arity c.symbol) → D :=
  fun i => a ⟨c.scope i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

omit [Fintype D] [DecidableEq D] in
theorem normalized_scope (c : Constraint Γ (Fin n)) :
    FiniteSupportMachine.normalize (scopeWord c)=ScopedTableMachine.scopeData (CSP.originalScope c) := by
  rw [FiniteSupportMachine.normalize_eq_sort,PartitionAssignedVariablesMachine.scopeData_eq_natSort]
  congr 1
  ext x
  simp [scopeWord,CSP.originalScope,List.mem_ofFn]

omit [DecidableEq D] in
theorem pullTuple_admissible (c : Constraint Γ (Fin n)) (a : CSP.originalScope c → D) :
    CSP.TupleAdmissible c CSP.fullDomains (pullTuple c a) := by
  refine ⟨fun _ => Finset.mem_univ _,?_⟩
  intro i j hij
  exact congrArg a (Subtype.ext hij)

omit [Fintype D] [DecidableEq D] in
theorem pullTuple_pins_consistent (c : Constraint Γ (Fin n)) (a : CSP.originalScope c → D) :
    Reduction.PinListConsistent (ScopePinMachine.pins (scopeWord c,List.ofFn (pullTuple c a))) := by
  rw [scopeWord,ConsistencyTupleMachine.scopePins_ofFn,ConsistencyPins.ofFn_iff]
  intro i j hij
  exact congrArg a (Subtype.ext (Fin.ext hij))

omit [Fintype D] [DecidableEq D] in
theorem pullTuple_lookup (c : Constraint Γ (Fin n)) (a : CSP.originalScope c → D) (x : CSP.originalScope c) :
    (ScopePinMachine.pins (scopeWord c,List.ofFn (pullTuple c a))).lookup x.val.val=some (a x) := by
  obtain ⟨i,_,hi⟩:=Finset.mem_image.mp x.property
  apply Reduction.pinMapOfList_eq_some_of_mem _ (pullTuple_pins_consistent c a)
  rw [scopeWord,ConsistencyTupleMachine.scopePins_ofFn]
  refine List.mem_ofFn.mpr ⟨i,?_⟩
  exact Prod.ext (congrArg Fin.val hi) (congrArg a (Subtype.ext hi))

omit [Fintype D] [DecidableEq D] in
theorem project_pullTuple (c : Constraint Γ (Fin n)) (a : CSP.originalScope c → D) :
    ScopedTupleProjectionMachine.project (List.ofFn (pullTuple c a),
      (scopeWord c,ScopedTableMachine.scopeData (CSP.originalScope c)))=
        ScopedTableMachine.tupleData (CSP.originalScope c) a := by
  have hmap : (ScopedTableMachine.scopeData (CSP.originalScope c)).map
      (fun x => (ScopePinMachine.pins (scopeWord c,List.ofFn (pullTuple c a))).lookup x)=
        (ScopedTableMachine.tupleData (CSP.originalScope c) a).map some := by
    unfold ScopedTableMachine.scopeData ScopedTableMachine.tupleData
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro x _
    exact pullTuple_lookup c a x
  rw [ScopedTupleProjectionMachine.project,hmap]
  simp only [List.flatMap_map,Option.toList_some,List.flatMap_singleton']

omit [Fintype D] [DecidableEq D] in
theorem factor_tuple (c : Constraint Γ (Fin n)) (z : Fin (Γ.arity c.symbol) → D)
    (hz : ∀i j,c.scope i=c.scope j → z i=z j) :
    ∃a : CSP.originalScope c → D,pullTuple c a=z := by
  classical
  have hpos (x : CSP.originalScope c) : ∃i,c.scope i=x.val := by
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp x.property
    exact ⟨i,hi⟩
  choose pos hpos using hpos
  refine ⟨fun x => z (pos x),?_⟩
  funext i
  exact hz _ i (hpos _)

theorem constraint_represents (c : Constraint Γ (Fin n)) :
    ScopedTableMachine.Represents (CSP.scopedConstraintOf c)
      (constraint Γ (BinaryInput.Unbounded.eraseConstraint c,List.ofFn (CSP.fullDomains : CSP.Domains (Fin n) D))) := by
  have hs := normalized_scope c
  have hnew : ScopedProjectionMachine.newScope
      ((scopeWord c,ArcSupportMachine.table Γ c.symbol),
        (List.ofFn (CSP.fullDomains : CSP.Domains (Fin n) D),scopeWord c))=
          ScopedTableMachine.scopeData (CSP.originalScope c) := (newScope_self _).trans hs
  simp only [ArcSupportMachine.table] at hnew
  have ht : ArcSupportMachine.tuples Γ c.symbol.val=ArcSupportMachine.table Γ c.symbol := ArcSupportMachine.tuples_name Γ c.symbol
  refine ⟨?_,?_⟩
  · exact (constraint_scope Γ _ _).trans hs
  · intro values
    change values∈ScopedProjectionMachine.rows
      ((scopeWord c,ArcSupportMachine.tuples Γ c.symbol.val),
        (List.ofFn (CSP.fullDomains : CSP.Domains (Fin n) D),scopeWord c)) ↔ _
    rw [ht,ScopedProjectionMachine.rows]
    simp only [ArcSupportMachine.table,List.mem_map,List.mem_filter,Finset.mem_toList]
    constructor
    · rintro ⟨row,⟨⟨z,hz,rfl⟩,hcheck⟩,hout⟩
      have hadm := (ConsistencyTupleMachine.check_admissible c CSP.fullDomains z).mp hcheck
      obtain ⟨a,ha⟩:=factor_tuple c z hadm.2
      refine ⟨a,?_,?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        simpa only [←ha,pullTuple] using hz
      · rw [←ha,hnew,project_pullTuple] at hout
        exact hout
    · rintro ⟨a,ha,hout⟩
      have htable : pullTuple c a∈Γ.table c.symbol := (Finset.mem_filter.mp ha).2
      refine ⟨List.ofFn (pullTuple c a),⟨⟨pullTuple c a,htable,rfl⟩,?_⟩,?_⟩
      · exact (ConsistencyTupleMachine.check_admissible c CSP.fullDomains _).mpr (pullTuple_admissible c a)
      · rw [hnew,project_pullTuple]
        exact hout

theorem initial_represents {d : ℕ} (q : Input Γ d) :
    ScopedInstanceMachine.Represents (CSP.scopedInstanceOf q.instance CSP.fullDomains)
      (initial Γ (BinaryInput.Unbounded.eraseInput q)) := by
  refine ⟨?_,?_,?_⟩
  · change UnitVectorMachine.indices q.declarations=ScopedTableMachine.scopeData Finset.univ
    have hdecl : q.declarations=List.replicate q.declarations.length () :=
      List.eq_replicate_length.mpr (fun u _ => Subsingleton.elim u ())
    calc
      _=UnitVectorMachine.indices (List.replicate q.declarations.length ()) := congrArg UnitVectorMachine.indices hdecl
      _=(List.finRange q.declarations.length).map Fin.val := UnitVectorMachine.indices_replicate _
      _=_ := by rw [PartitionAssignedVariablesMachine.scopeData_eq_sorted,Fin.sort_univ]
  · change q.declarations.map (fun _ => (Finset.univ : Finset D))=List.ofFn CSP.fullDomains
    change q.declarations.map (fun _ => (Finset.univ : Finset D))=List.ofFn (fun _ : Fin q.declarations.length => (Finset.univ : Finset D))
    simp only [List.map_const',List.ofFn_const]
  · change List.Forall₂ ScopedTableMachine.Represents (q.constraints.map CSP.scopedConstraintOf)
      ((q.constraints.map BinaryInput.Unbounded.eraseConstraint).map
        (fun c => constraint Γ (c,q.declarations.map (fun _ => (Finset.univ : Finset D)))))
    have hdom : q.declarations.map (fun _ => (Finset.univ : Finset D))=
        List.ofFn (CSP.fullDomains : CSP.Domains (Fin q.declarations.length) D) := by
      change q.declarations.map (fun _ => (Finset.univ : Finset D))=List.ofFn (fun _ : Fin q.declarations.length => (Finset.univ : Finset D))
      simp only [List.map_const',List.ofFn_const]
    rw [hdom,List.map_map]
    have hlist (cs : List (Constraint Γ (Fin q.declarations.length))) :
        List.Forall₂ ScopedTableMachine.Represents (cs.map CSP.scopedConstraintOf)
          (cs.map (fun c => constraint Γ (BinaryInput.Unbounded.eraseConstraint c,
            List.ofFn (CSP.fullDomains : CSP.Domains (Fin q.declarations.length) D)))) := by
      induction cs with
      | nil => exact .nil
      | cons c cs ih => exact .cons (constraint_represents c) ih
    exact hlist q.constraints

theorem parse_encode {d : ℕ} (q : Input Γ d) :
    parse Γ d ((BinaryInput.inputCodec Γ d).encode q)=
      (true,initial Γ (BinaryInput.Unbounded.eraseInput q)) := by
  rw [parse,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true]
  rw [BinaryInput.Unbounded.input_encode_erase,PrefixCodec.decode_encode,Option.getD_some]

theorem parse_success_represents {d : ℕ} (bits : Bits) (q : Input Γ d)
    (h : (BinaryInput.inputCodec Γ d).decode bits=some q) :
    (parse Γ d bits).1=true ∧ ScopedInstanceMachine.Represents
      (CSP.scopedInstanceOf q.instance CSP.fullDomains) (parse Γ d bits).2 := by
  have he := (BinaryInput.input_decode_eq_some_iff Γ d bits q).mp h
  rw [he,parse_encode]
  exact ⟨rfl,initial_represents q⟩

theorem parse_valid_flag (Γ : Language D) (d : ℕ) (bits : Bits) :
    (parse Γ d bits).1=((BinaryInput.inputCodec Γ d).decode bits).isSome :=
  InputValidationMachine.bitsCheck_eq Γ d bits

end ImpDichotomy.Complexity.InitialScopedInstanceMachine
