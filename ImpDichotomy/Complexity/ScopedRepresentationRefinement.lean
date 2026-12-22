import ImpDichotomy.Complexity.MachineIrreducibilityFiberInputs
import ImpDichotomy.Complexity.MachineScopedFeasibility

/-! # Representation-general refinement of scoped preprocessing

Arbitrary explicit row order and repeated rows represent the same finite
constraint. These lemmas show that source edges and queries depend only on
that exact relation semantics. Fibre writers preserve the representation,
so recursive inputs do not need an unproved canonicalization algorithm.
-/

namespace ImpDichotomy.Complexity

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n k m : ℕ}

theorem ScopedTableMachine.binaryProjection_of_represents (c : CSP.ScopedConstraint (Fin n) D)
    (raw : ScopedTableMachine.ConstraintData (D := D)) (hraw : ScopedTableMachine.Represents c raw)
    (domains : CSP.Domains (Fin n) D) (x y : c.scope) :
    ScopedTableMachine.binaryProjection (raw,((x.val.val,y.val.val),List.ofFn domains))=c.binaryProjection domains x y := by
  apply Finset.ext
  rintro ⟨a,b⟩
  rw [ScopedTableMachine.mem_binaryProjection,CSP.ScopedConstraint.mem_binaryProjection]
  simp only [ScopedTableMachine.allowed,ScopedTableMachine.query,Bool.and_eq_true,
    PairSupportMachine.consistent_canonical,PairSupportMachine.pinWord]
  constructor
  · rintro ⟨hxy,h⟩
    obtain ⟨u,hu,hadm,hx,hy⟩:=(ScopedTableMachine.existsTuple_pair_of_represents c raw hraw domains x.val y.val a b hxy).mp h
    exact ⟨u,hu,hadm,hx x rfl,hy y rfl⟩
  · rintro ⟨u,hu,hadm,hx,hy⟩
    have hxy : x.val=y.val → a=b := fun he => hx.symm.trans ((congrArg u (Subtype.ext he)).trans hy)
    refine ⟨hxy,(ScopedTableMachine.existsTuple_pair_of_represents c raw hraw domains x.val y.val a b hxy).mpr ⟨u,hu,hadm,?_,?_⟩⟩
    · intro z hz
      exact (congrArg u (Subtype.ext hz)).trans hx
    · intro z hz
      exact (congrArg u (Subtype.ext hz)).trans hy

theorem PartitionEdgeMachine.atConstraint_eq_canonical (c : CSP.ScopedConstraint (Fin n) D)
    (raw : ScopedTableMachine.ConstraintData (D := D)) (hraw : ScopedTableMachine.Represents c raw)
    (domains : CSP.Domains (Fin n) D) :
    PartitionEdgeMachine.atConstraint (raw,List.ofFn domains)=
      PartitionEdgeMachine.atConstraint (ScopedTableMachine.eraseConstraint c,List.ofFn domains) := by
  unfold PartitionEdgeMachine.atConstraint
  rw [hraw.1]
  change ((ScopedTableMachine.scopeData c.scope).product (ScopedTableMachine.scopeData c.scope)).map _=
    ((ScopedTableMachine.scopeData c.scope).product (ScopedTableMachine.scopeData c.scope)).map _
  apply List.map_congr_left
  intro xy hxy
  rcases xy with ⟨i,j⟩
  obtain ⟨hx,hy⟩:=List.mem_product.mp hxy
  obtain ⟨x,hscopeX,rfl⟩:=(PartitionAssignedVariablesMachine.mem_scopeData c.scope i).mp hx
  obtain ⟨y,hscopeY,rfl⟩:=(PartitionAssignedVariablesMachine.mem_scopeData c.scope j).mp hy
  change ((x.val,y.val),ScopedTableMachine.binaryProjection (raw,((x.val,y.val),List.ofFn domains)))=
    ((x.val,y.val),ScopedTableMachine.binaryProjection (ScopedTableMachine.eraseConstraint c,((x.val,y.val),List.ofFn domains)))
  rw [ScopedTableMachine.binaryProjection_of_represents c raw hraw domains ⟨x,hscopeX⟩ ⟨y,hscopeY⟩,
    ScopedTableMachine.binaryProjection_canonical c domains ⟨x,hscopeX⟩ ⟨y,hscopeY⟩]

theorem PartitionEdgeMachine.flatMap_eq_canonical (cs : List (CSP.ScopedConstraint (Fin n) D))
    (rs : List (ScopedTableMachine.ConstraintData (D := D)))
    (hcs : List.Forall₂ ScopedTableMachine.Represents cs rs) (domains : CSP.Domains (Fin n) D) :
    rs.flatMap (fun c => PartitionEdgeMachine.atConstraint (c,List.ofFn domains))=
      cs.flatMap (fun c => PartitionEdgeMachine.atConstraint (ScopedTableMachine.eraseConstraint c,List.ofFn domains)) := by
  induction hcs with
  | nil => rfl
  | @cons c r cs rs hc hcs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,PartitionEdgeMachine.atConstraint_eq_canonical c r hc domains,ih]

theorem PartitionEdgeMachine.edges_eq_canonical (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    PartitionEdgeMachine.edges (raw.2.2,raw.2.1)=
      PartitionEdgeMachine.edges ((ScopedInstanceMachine.canonical P).2.2,(ScopedInstanceMachine.canonical P).2.1) := by
  rw [hraw.2.1]
  change raw.2.2.flatMap (fun c => PartitionEdgeMachine.atConstraint (c,List.ofFn P.domains))=
    (P.constraints.map ScopedTableMachine.eraseConstraint).flatMap (fun c => PartitionEdgeMachine.atConstraint (c,List.ofFn P.domains))
  rw [List.flatMap_map]
  exact PartitionEdgeMachine.flatMap_eq_canonical P.constraints raw.2.2 hraw.2.2 P.domains

theorem IrreducibilityQueryMachine.queries_eq_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    IrreducibilityQueryMachine.queries domain w raw=IrreducibilityQueryMachine.queries domain w (ScopedInstanceMachine.canonical P) := by
  unfold IrreducibilityQueryMachine.queries
  rw [PartitionEdgeMachine.edges_eq_canonical P raw hraw,hraw.1,hraw.2.1]
  rfl

theorem IrreducibilityFiberMachine.state_eq_canonical (q : IrreducibilityQueryMachine.Query (D := D) (k := k))
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    IrreducibilityFiberMachine.state (q,raw)=IrreducibilityFiberMachine.state (q,ScopedInstanceMachine.canonical P) := by
  unfold IrreducibilityFiberMachine.state
  rw [PartitionEdgeMachine.edges_eq_canonical P raw hraw,hraw.2.1]
  rfl

theorem IrreducibilityFiberMachine.prepared_represents_of_representation (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (q : CSP.IrreducibilityQuery domain w P hP) :
    ScopedInstanceMachine.Represents (CSP.propagatedProjection P hP q.1.1 q.1.2.val.partition)
      (IrreducibilityFiberMachine.prepare (IrreducibilityQueryMachine.eraseQuery domain w P hP q,raw)).1 := by
  rw [IrreducibilityFiberMachine.prepare,IrreducibilityFiberMachine.state_eq_canonical _ P raw hraw,
    IrreducibilityFiberMachine.state_canonical,hraw.1,PartitionAssignedVariablesMachine.assigned_canonical]
  exact ScopedInstanceMachine.project_represents P raw hraw _

theorem IrreducibilityFiberMachine.fiber_represents_of_representation (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (q : CSP.IrreducibilityQuery domain w P hP)
    (a : D) (ha : a∈P.domains q.variable.val) :
    ScopedInstanceMachine.Represents (q.fiberInstance a ha)
      (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,raw),a)) := by
  let Q:=CSP.propagatedProjection P hP q.1.1 q.1.2.val.partition
  let H:=CSP.propagatedPartitionState P hP q.1.1 q.1.2.val.partition
  let F:=CSP.propagatedFamily P hP q.1.1 q.1.2.val.partition
  have hF : ∀x : Q.vars,H x.val=some (F x) := fun x => P.assignedFamily_state H x
  have hp:=IrreducibilityFiberMachine.prepared_represents_of_representation domain w P hP raw hraw q
  have hs : (IrreducibilityFiberMachine.prepare (IrreducibilityQueryMachine.eraseQuery domain w P hP q,raw)).2=
      PartitionUpdateMachine.eraseState H (IrreducibilityFiberMachine.labelBound domain w P hP q) := by
    change IrreducibilityFiberMachine.state (_,raw)=_
    rw [IrreducibilityFiberMachine.state_eq_canonical _ P raw hraw]
    exact IrreducibilityFiberMachine.state_canonical domain w P hP q
  refine ⟨hp.1,?_,hp.2.2⟩
  change PartitionFiberDomainsMachine.domains _=List.ofFn (Q.pinnedFiberDomains F q.2 a ha)
  rw [hp.1,hp.2.1,hs]
  exact PartitionFiberDomainsMachine.domains_canonical Q H F hF q.2 a ha (IrreducibilityFiberMachine.labelBound domain w P hP q)

theorem ScopedFeasibilityMachine.feasible_eq_canonical (c : CSP.ScopedConstraint (Fin n) D)
    (raw : ScopedTableMachine.ConstraintData (D := D)) (hraw : ScopedTableMachine.Represents c raw) (domains : CSP.Domains (Fin n) D) :
    ScopedFeasibilityMachine.feasible (raw,List.ofFn domains)=ScopedFeasibilityMachine.feasible (ScopedTableMachine.eraseConstraint c,List.ofFn domains) := by
  apply Bool.eq_iff_iff.mpr
  rw [ScopedFeasibilityMachine.feasible,ScopedFeasibilityMachine.feasible,
    ScopedTableMachine.existsTuple_feasible_of_represents c raw hraw,ScopedTableMachine.existsTuple_feasible]

theorem ScopedFeasibilityMachine.all_list_eq_canonical (cs : List (CSP.ScopedConstraint (Fin n) D))
    (rs : List (ScopedTableMachine.ConstraintData (D := D)))
    (hcs : List.Forall₂ ScopedTableMachine.Represents cs rs) (domains : CSP.Domains (Fin n) D) :
    rs.all (fun c => ScopedFeasibilityMachine.feasible (c,List.ofFn domains))=
      cs.all (fun c => ScopedFeasibilityMachine.feasible (ScopedTableMachine.eraseConstraint c,List.ofFn domains)) := by
  induction hcs with
  | nil => rfl
  | @cons c r cs rs hc hcs ih =>
    simp only [List.all_cons]
    rw [ScopedFeasibilityMachine.feasible_eq_canonical c r hc domains,ih]

theorem ScopedFeasibilityMachine.rejects_eq_canonical (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    ScopedFeasibilityMachine.rejects raw=ScopedFeasibilityMachine.rejects (ScopedInstanceMachine.canonical P) := by
  have hall : ScopedFeasibilityMachine.allFeasible raw=ScopedFeasibilityMachine.allFeasible (ScopedInstanceMachine.canonical P) := by
    change raw.2.2.all (fun c => ScopedFeasibilityMachine.feasible (c,raw.2.1))=
      (P.constraints.map ScopedTableMachine.eraseConstraint).all (fun c => ScopedFeasibilityMachine.feasible (c,List.ofFn P.domains))
    rw [hraw.2.1,List.all_map]
    exact ScopedFeasibilityMachine.all_list_eq_canonical P.constraints raw.2.2 hraw.2.2 P.domains
  have hempty : ScopedFeasibilityMachine.hasEmpty raw=ScopedFeasibilityMachine.hasEmpty (ScopedInstanceMachine.canonical P) := by
    unfold ScopedFeasibilityMachine.hasEmpty
    rw [hraw.1,hraw.2.1]
    rfl
  simp only [ScopedFeasibilityMachine.rejects,hall,hempty]

end ImpDichotomy.Complexity
