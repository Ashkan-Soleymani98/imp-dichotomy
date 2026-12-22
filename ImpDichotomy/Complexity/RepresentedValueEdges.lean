import ImpDichotomy.Complexity.LinkedDomainPropagationCorrectness
import ImpDichotomy.Complexity.ScopedTableRepresentation
import ImpDichotomy.CSP.ScopedValueComponents

/-! # Actual value edges are independent of represented table row order and duplicates -/

namespace ImpDichotomy.Complexity.ScopedTableMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem binaryProjection_of_represents (c : CSP.ScopedConstraint (Fin n) D)
    (raw : ConstraintData (D := D)) (hraw : Represents c raw)
    (domains : CSP.Domains (Fin n) D) (x y : c.scope) :
    binaryProjection (raw,((x.val.val,y.val.val),List.ofFn domains))=c.binaryProjection domains x y := by
  ext ab
  rcases ab with ⟨a,b⟩
  rw [mem_binaryProjection,CSP.ScopedConstraint.mem_binaryProjection]
  simp only [allowed,query,Bool.and_eq_true,PairSupportMachine.consistent_canonical,PairSupportMachine.pinWord]
  constructor
  · rintro ⟨hxy,h⟩
    obtain ⟨u,hu,hadm,hx,hy⟩ := (existsTuple_pair_of_represents c raw hraw domains x.val y.val a b hxy).mp h
    exact ⟨u,hu,hadm,hx x rfl,hy y rfl⟩
  · rintro ⟨u,hu,hadm,hx,hy⟩
    have hxy : x.val=y.val → a=b := by
      intro he
      exact hx.symm.trans ((congrArg u (Subtype.ext he)).trans hy)
    refine ⟨hxy,(existsTuple_pair_of_represents c raw hraw domains x.val y.val a b hxy).mpr
      ⟨u,hu,hadm,?_,?_⟩⟩
    · intro z hz
      exact (congrArg u (Subtype.ext hz)).trans hx
    · intro z hz
      exact (congrArg u (Subtype.ext hz)).trans hy

end ImpDichotomy.Complexity.ScopedTableMachine

namespace ImpDichotomy.Complexity.PartitionEdgeMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem atConstraint_of_represents (c : CSP.ScopedConstraint (Fin n) D)
    (raw : ScopedTableMachine.ConstraintData (D := D)) (hraw : ScopedTableMachine.Represents c raw)
    (domains : CSP.Domains (Fin n) D) :
    atConstraint (raw,List.ofFn domains)=atConstraint (ScopedTableMachine.eraseConstraint c,List.ofFn domains) := by
  rw [atConstraint,atConstraint,hraw.1]
  apply List.map_congr_left
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb⟩ := List.mem_product.mp hab
  obtain ⟨x,_,hx⟩ := List.mem_map.mp ha
  obtain ⟨y,_,hy⟩ := List.mem_map.mp hb
  subst a
  subst b
  dsimp only [edge]
  apply Prod.ext
  · rfl
  · exact (ScopedTableMachine.binaryProjection_of_represents c raw hraw domains x y).trans
      (ScopedTableMachine.binaryProjection_canonical c domains x y).symm

theorem edges_of_represents (cs : List (CSP.ScopedConstraint (Fin n) D))
    (raws : List (ScopedTableMachine.ConstraintData (D := D)))
    (hraws : List.Forall₂ ScopedTableMachine.Represents cs raws) (domains : CSP.Domains (Fin n) D) :
    edges (raws,List.ofFn domains)=edges (cs.map ScopedTableMachine.eraseConstraint,List.ofFn domains) := by
  induction hraws with
  | nil => rfl
  | @cons c raw cs raws hhead htail ih =>
    simp only [edges,List.map_cons,List.flatMap_cons]
    rw [atConstraint_of_represents c raw hhead domains]
    exact congrArg (fun tail => atConstraint (ScopedTableMachine.eraseConstraint c,List.ofFn domains)++tail) ih

theorem edges_valueEdges (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    edges (raw.2.2,raw.2.1)=P.valueEdges.map LinkedDomainPropagationMachine.eraseEdge := by
  rw [hraw.2.1,edges_of_represents P.constraints raw.2.2 hraw.2.2 P.domains,edges_canonical P hP]
  simp only [CSP.actualPartitionEdges,CSP.ScopedInstance.valueEdges,List.map_flatMap,List.map_map,
    Function.comp_def,PartitionUpdateMachine.eraseEdge,CSP.constraintPartitionEdge,
    LinkedDomainPropagationMachine.eraseEdge]

end ImpDichotomy.Complexity.PartitionEdgeMachine
