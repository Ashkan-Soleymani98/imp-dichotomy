import ImpDichotomy.Complexity.MachineScopedTables
import ImpDichotomy.Algorithm.FiniteScopeIndices
import ImpDichotomy.CSP.Irreducibility

/-! # Exact admissibility of explicit scoped tuple words -/

namespace ImpDichotomy.Complexity.ScopedTableMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def scopeData (S : Finset (Fin n)) : List ℕ := (finiteScopeEnumeration S).map (fun x => x.val.val)
def tupleData (S : Finset (Fin n)) (a : S → D) : List D := (finiteScopeEnumeration S).map a

noncomputable def eraseConstraint (c : CSP.ScopedConstraint (Fin n) D) : ConstraintData (D := D) :=
  (scopeData c.scope,c.table.toList.map (tupleData c.scope))

omit [Fintype D] [DecidableEq D] in
theorem all_scope_get (S : Finset (Fin n)) (P : S → Prop) :
    (∀i : Fin (finiteScopeEnumeration S).length,P ((finiteScopeEnumeration S).get i)) ↔ ∀x,P x := by
  constructor
  · intro h x
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp (finiteScopeEnumeration_complete S x)
    simpa only [hi] using h i
  · intro h i
    exact h _

theorem check_scoped (c : CSP.ScopedConstraint (Fin n) D) (domains : CSP.Domains (Fin n) D) (a : c.scope → D) :
    ConsistencyTupleMachine.check (tupleData c.scope a,(scopeData c.scope,(List.ofFn domains,[])))=true ↔ c.Admissible domains a := by
  let xs:=finiteScopeEnumeration c.scope
  have hv : List.ofFn (fun i : Fin xs.length => a (xs.get i))=tupleData c.scope a := by
    simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map xs a
  have hs : List.ofFn (fun i : Fin xs.length => (xs.get i).val.val)=scopeData c.scope := by
    simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map xs (fun x => x.val.val)
  rw [←hv,←hs,ConsistencyTupleMachine.check,Bool.and_eq_true,Bool.and_eq_true]
  simp only [List.length_ofFn,decide_true,true_and,ConsistencyTupleMachine.domainsCheck_ofFn,
    ConsistencyTupleMachine.pins,ConsistencyTupleMachine.scopePins_ofFn,List.append_nil,
    PinConsistencyMachine.check_eq_true_iff,ConsistencyPins.ofFn_iff]
  have hrep : ∀i j : Fin xs.length,(xs.get i).val.val=(xs.get j).val.val → a (xs.get i)=a (xs.get j) :=
    fun _ _ he => congrArg a (Subtype.ext (Fin.ext he))
  constructor
  · intro h
    exact (all_scope_get c.scope (fun x => a x∈domains x.val)).mp h.1
  · intro h
    exact ⟨(all_scope_get c.scope (fun x => a x∈domains x.val)).mpr h,hrep⟩

theorem check_scoped_pair (c : CSP.ScopedConstraint (Fin n) D) (domains : CSP.Domains (Fin n) D)
    (a : c.scope → D) (x y : Fin n) (b e : D) (hxy : x=y → b=e) :
    ConsistencyTupleMachine.check (tupleData c.scope a,(scopeData c.scope,(List.ofFn domains,[(x.val,b),(y.val,e)])))=true ↔
      c.Admissible domains a ∧ (∀z : c.scope,z.val=x → a z=b) ∧ (∀z : c.scope,z.val=y → a z=e) := by
  let xs:=finiteScopeEnumeration c.scope
  have hv : List.ofFn (fun i : Fin xs.length => a (xs.get i))=tupleData c.scope a := by
    simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map xs a
  have hs : List.ofFn (fun i : Fin xs.length => (xs.get i).val.val)=scopeData c.scope := by
    simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map xs (fun x => x.val.val)
  rw [←hv,←hs,ConsistencyTupleMachine.check,Bool.and_eq_true,Bool.and_eq_true]
  simp only [List.length_ofFn,decide_true,true_and,ConsistencyTupleMachine.domainsCheck_ofFn,
    ConsistencyTupleMachine.pins,ConsistencyTupleMachine.scopePins_ofFn,
    PinConsistencyMachine.check_eq_true_iff,ConsistencyPins.ofFn_append_pair_iff _ _ _ _ _ _ (fun he => hxy (Fin.ext he))]
  have hrep : ∀i j : Fin xs.length,(xs.get i).val.val=(xs.get j).val.val → a (xs.get i)=a (xs.get j) :=
    fun _ _ he => congrArg a (Subtype.ext (Fin.ext he))
  constructor
  · rintro ⟨hdom,_,hx,hy⟩
    refine ⟨(all_scope_get c.scope (fun z => a z∈domains z.val)).mp hdom,?_,?_⟩
    · apply (all_scope_get c.scope (fun z => z.val=x → a z=b)).mp
      intro i hi
      exact hx i (congrArg Fin.val hi)
    · apply (all_scope_get c.scope (fun z => z.val=y → a z=e)).mp
      intro i hi
      exact hy i (congrArg Fin.val hi)
  · rintro ⟨hdom,hx,hy⟩
    exact ⟨(all_scope_get c.scope (fun z => a z∈domains z.val)).mpr hdom,hrep,
      (fun i hi => hx (xs.get i) (Fin.ext hi)),fun i hi => hy (xs.get i) (Fin.ext hi)⟩

theorem existsTuple_feasible (c : CSP.ScopedConstraint (Fin n) D) (domains : CSP.Domains (Fin n) D) :
    existsTuple (eraseConstraint c,(List.ofFn domains,[]))=true ↔ ∃a∈c.table,c.Admissible domains a := by
  simp only [existsTuple,eraseConstraint,List.any_map,Function.comp_def,List.any_eq_true,Finset.mem_toList,check_scoped]

theorem existsTuple_pair (c : CSP.ScopedConstraint (Fin n) D) (domains : CSP.Domains (Fin n) D)
    (x y : Fin n) (b e : D) (hxy : x=y → b=e) :
    existsTuple (eraseConstraint c,(List.ofFn domains,[(x.val,b),(y.val,e)]))=true ↔
      ∃a∈c.table,c.Admissible domains a ∧ (∀z : c.scope,z.val=x → a z=b) ∧ (∀z : c.scope,z.val=y → a z=e) := by
  simp only [existsTuple,eraseConstraint,List.any_map,Function.comp_def,List.any_eq_true,Finset.mem_toList,
    check_scoped_pair _ _ _ _ _ _ _ hxy]

theorem binaryProjection_canonical (c : CSP.ScopedConstraint (Fin n) D) (domains : CSP.Domains (Fin n) D) (x y : c.scope) :
    binaryProjection (eraseConstraint c,((x.val.val,y.val.val),List.ofFn domains))=c.binaryProjection domains x y := by
  apply Finset.ext
  rintro ⟨a,b⟩
  rw [mem_binaryProjection,CSP.ScopedConstraint.mem_binaryProjection]
  simp only [allowed,query,Bool.and_eq_true,PairSupportMachine.consistent_canonical,PairSupportMachine.pinWord]
  constructor
  · rintro ⟨hxy,h⟩
    obtain ⟨u,hu,hadm,hx,hy⟩:=(existsTuple_pair c domains x.val y.val a b hxy).mp h
    exact ⟨u,hu,hadm,hx x rfl,hy y rfl⟩
  · rintro ⟨u,hu,hadm,hx,hy⟩
    have hxy : x.val=y.val → a=b := by
      intro he
      have hsub : x=y := Subtype.ext he
      exact hx.symm.trans ((congrArg u hsub).trans hy)
    refine ⟨hxy,(existsTuple_pair c domains x.val y.val a b hxy).mpr ⟨u,hu,hadm,?_,?_⟩⟩
    · intro z hz
      exact (congrArg u (Subtype.ext hz)).trans hx
    · intro z hz
      exact (congrArg u (Subtype.ext hz)).trans hy

end ImpDichotomy.Complexity.ScopedTableMachine
