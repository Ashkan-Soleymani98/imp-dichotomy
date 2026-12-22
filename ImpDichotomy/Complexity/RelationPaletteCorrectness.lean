import ImpDichotomy.Complexity.MachineRelationPalette

/-! # Exact set semantics and compatibility of fixed-palette table coding -/

namespace ImpDichotomy.Complexity.RelationPaletteMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

omit [Fintype D] [DecidableEq D] in
theorem tupleData_eq_ofFn (S : Finset (Fin n)) (a : S → D) :
    List.ofFn (fun i => a ((finiteScopeIndex S).symm i))=ScopedTableMachine.tupleData S a := by
  apply List.ext_getElem (by simp [ScopedTableMachine.tupleData,finiteScopeEnumeration_length])
  intro i hi hj
  simp only [List.getElem_ofFn,ScopedTableMachine.tupleData,List.getElem_map]
  rfl

def template (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card≤R) : Palette D R :=
  ⟨⟨c.scope.card,by omega⟩,c.table.image (fun a i => a ((finiteScopeIndex c.scope).symm i))⟩

omit [Fintype D] [DecidableEq D] in
theorem mem_rows (p : Palette D R) (values : List D) :
    values∈rows p ↔ ∃a∈p.2,List.ofFn a=values := by
  simp only [rows,List.mem_map,Finset.mem_toList]

omit [Fintype D] in
theorem rows_template (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card≤R) (values : List D) :
    values∈rows (template c hc) ↔ ∃a∈c.table,ScopedTableMachine.tupleData c.scope a=values := by
  rw [mem_rows]
  simp only [template,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,he⟩
    exact ⟨a,ha,(tupleData_eq_ofFn c.scope a).symm.trans he⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨_,⟨a,ha,rfl⟩,(tupleData_eq_ofFn c.scope a).trans he⟩

omit [Fintype D] in
theorem rows_injective (p q : Palette D R) (hdegree : p.1.val=q.1.val)
    (hrows : (rows p).toFinset=(rows q).toFinset) : p=q := by
  rcases p with ⟨r,s⟩
  rcases q with ⟨t,u⟩
  have hrt : r=t := Fin.ext hdegree
  subst t
  apply congrArg (Sigma.mk r)
  apply Finset.ext
  intro a
  have hm : ∀s : Finset (Fin r.val → D),List.ofFn a∈rows (⟨r,s⟩ : Palette D R) ↔ a∈s := by
    intro s
    rw [mem_rows]
    constructor
    · rintro ⟨b,hb,he⟩
      have hba : b=a := List.ofFn_injective he
      exact hba ▸ hb
    · intro ha
      exact ⟨a,ha,rfl⟩
  have hh := Finset.ext_iff.mp hrows (List.ofFn a)
  simpa only [List.mem_toFinset,hm] using hh

omit [Fintype D] in
theorem tableMatches_eq_true (p : Palette D R) (raw : ScopedTableMachine.ConstraintData (D := D)) :
    tableMatches (p,raw)=true ↔ p.1.val=raw.1.length ∧ raw.2.toFinset=(rows p).toFinset := by
  rw [tableMatches,Bool.and_eq_true,decide_eq_true_eq,ListMembershipMachine.setEqual_eq_true]

theorem tableMatches_template (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card≤R)
    (raw : ScopedTableMachine.ConstraintData (D := D)) (hraw : ScopedTableMachine.Represents c raw) :
    tableMatches (template c hc,raw)=true := by
  apply (tableMatches_eq_true _ _).mpr
  refine ⟨?_,?_⟩
  · change c.scope.card=raw.1.length
    rw [hraw.1]
    simp only [ScopedTableMachine.scopeData,List.length_map,finiteScopeEnumeration_length]
  · ext values
    simp only [List.mem_toFinset,hraw.2,rows_template]

theorem tableMatches_unique (raw : ScopedTableMachine.ConstraintData (D := D)) (p q : Palette D R)
    (hp : tableMatches (p,raw)=true) (hq : tableMatches (q,raw)=true) : p=q := by
  obtain ⟨hpdeg,hprows⟩:=(tableMatches_eq_true _ _).mp hp
  obtain ⟨hqdeg,hqrows⟩:=(tableMatches_eq_true _ _).mp hq
  exact rows_injective p q (hpdeg.trans hqdeg.symm) (hprows.symm.trans hqrows)

private theorem select_candidates_unique (raw : ScopedTableMachine.ConstraintData (D := D))
    (p : Palette D R) (hp : tableMatches (p,raw)=true) (xs : List (Palette D R)) (hmem : p∈xs) :
    (FindFirstMachine.select Prod.fst (false,fallback) (xs.map (fun q => candidate (q,raw)))).2.2=p := by
  induction xs with
  | nil => simp only [List.not_mem_nil] at hmem
  | cons q xs ih =>
    by_cases hq : tableMatches (q,raw)=true
    · simp only [List.map_cons,FindFirstMachine.select,candidate,hq,if_true]
      exact tableMatches_unique raw q p hq hp
    · have hqf : tableMatches (q,raw)=false := Bool.eq_false_iff.mpr hq
      have hpxs : p∈xs := by
        rcases List.mem_cons.mp hmem with he|he
        · exact False.elim (hq (he ▸ hp))
        · exact he
      simpa only [List.map_cons,FindFirstMachine.select,candidate,hqf,Bool.false_eq_true,if_false] using ih hpxs

theorem classify_of_tableMatches (raw : ScopedTableMachine.ConstraintData (D := D)) (p : Palette D R)
    (hp : tableMatches (p,raw)=true) : classify raw=p :=
  select_candidates_unique raw p hp _ (Finset.mem_toList.mpr (Finset.mem_univ _))

theorem classify_represents (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card≤R)
    (raw : ScopedTableMachine.ConstraintData (D := D)) (hraw : ScopedTableMachine.Represents c raw) :
    classify raw=template c hc := classify_of_tableMatches raw _ (tableMatches_template c hc raw hraw)

theorem language_template (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card≤R) :
    (enumeration.symm (enumeration (template c hc)))=template c hc := Equiv.symm_apply_apply _ _

end ImpDichotomy.Complexity.RelationPaletteMachine
