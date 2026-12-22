import ImpDichotomy.CSP.ScopedSubdirectSolutions

/-!
# Actual finite assignment relations for constraint paths

Every path receives fresh copies of all argument positions in its links.
Adjacent endpoint values are equated. Repeated positions in an original
scope retain their coherence conditions. Restricting these actual copied
values to smaller domains is exactly the original path support relation.
-/

namespace ImpDichotomy.CSP

open Algebra

variable {X D : Type} [DecidableEq X] [DecidableEq D] {Γ : Language D}
    {P : Instance Γ X} {r : ℕ} {w : (Fin r → D) → D} {x y : X}

structure ConstraintPath.AssignmentPresentation (domains : Domains X D)
    (w : (Fin r → D) → D) (path : ConstraintPath P x y) where
  Index : Type
  enumeration : Fintype Index
  parent : Index → X
  first : Index
  last : Index
  first_scope : parent first=x
  last_scope : parent last=y
  rows : Set (Index → D)
  closed : IsSubuniverse (powerOperation w) rows
  in_domains : ∀ row ∈ rows,∀ i,row i ∈ domains (parent i)
  supports_iff : ∀ B : Domains X D,(∀ z,B z ⊆ domains z) → ∀ a b,
    path.Supports B a b ↔ ∃ row∈rows,(∀ i,row i ∈ B (parent i)) ∧ row first=a ∧ row last=b

instance {domains : Domains X D} {path : ConstraintPath P x y}
    (T : path.AssignmentPresentation domains w) : Fintype T.Index := T.enumeration

noncomputable def ConstraintPath.assignmentPresentation (domains : Domains X D)
    (hw : Preserves Γ w) (hdomains : ∀ z,IsSubuniverse w (domains z : Set D))
    (path : ConstraintPath P x y) : path.AssignmentPresentation domains w := by
  induction path with
  | nil x =>
    exact {
      Index := Unit
      enumeration := inferInstance
      parent := fun _ => x
      first := ()
      last := ()
      first_scope := rfl
      last_scope := rfl
      rows := {row | row () ∈ domains x}
      closed := fun args hargs => hdomains x (fun j => args j ()) hargs
      in_domains := fun row hrow i => by cases i; exact hrow
      supports_iff := by
        intro B hBA a b
        constructor
        · rintro ⟨rfl,ha⟩
          exact ⟨fun _ => a,hBA x ha,fun _ => ha,rfl,rfl⟩
        · rintro ⟨row,_,hrow,hfirst,hlast⟩
          exact ⟨hfirst.symm.trans hlast,hfirst ▸ hrow ()⟩
    }
  | @cons x z y link rest T =>
    let J := Fin (Γ.arity link.constraint.symbol)
    let parent : J ⊕ T.Index → X := Sum.elim link.constraint.scope T.parent
    let rows : Set ((J ⊕ T.Index) → D) := {row |
      (fun i => row (.inl i)) ∈ Γ.table link.constraint.symbol ∧
      TupleAdmissible link.constraint domains (fun i => row (.inl i)) ∧
      (fun i => row (.inr i)) ∈ T.rows ∧ row (.inl link.last)=row (.inr T.first)}
    refine {
      Index := J ⊕ T.Index
      enumeration := inferInstance
      parent := parent
      first := .inl link.first
      last := .inr T.last
      first_scope := link.first_scope
      last_scope := T.last_scope
      rows := rows
      closed := ?_
      in_domains := ?_
      supports_iff := ?_
    }
    · intro args hargs
      exact ⟨hw _ (fun j i => args j (.inl i)) (fun j => (hargs j).1),
        tupleAdmissible_operation hdomains link.constraint (fun j i => args j (.inl i))
          (fun j => (hargs j).2.1),
        T.closed (fun j i => args j (.inr i)) (fun j => (hargs j).2.2.1),
        congrArg w (funext (fun j => (hargs j).2.2.2))⟩
    · intro row hrow i
      cases i with
      | inl i => exact hrow.2.1.1 i
      | inr i => exact T.in_domains _ hrow.2.2.1 i
    · intro B hBA a b
      constructor
      · rintro ⟨c,⟨u,hu,hadm,hfirst,hlast⟩,hrest⟩
        obtain ⟨tail,htail,htailB,htfirst,htlast⟩ := (T.supports_iff B hBA c b).mp hrest
        refine ⟨Sum.elim u tail,⟨hu,tupleAdmissible_mono link.constraint hBA hadm,htail,hlast.trans htfirst.symm⟩,?_,hfirst,htlast⟩
        intro i
        cases i with
        | inl i => exact hadm.1 i
        | inr i => exact htailB i
      · rintro ⟨row,hrow,hrowB,hfirst,hlast⟩
        refine ⟨row (.inr T.first),?_,?_⟩
        · exact ⟨(fun i => row (.inl i)),hrow.1,
            ⟨fun i => hrowB (.inl i),hrow.2.1.2⟩,hfirst,hrow.2.2.2⟩
        · exact (T.supports_iff B hBA _ _).mpr
            ⟨(fun i => row (.inr i)),hrow.2.2.1,(fun i => hrowB (.inr i)),rfl,hlast⟩

end ImpDichotomy.CSP
