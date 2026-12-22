import ImpDichotomy.CSP.ConstraintTupleExtensions
import ImpDichotomy.CSP.HeterogeneousRenaming
import ImpDichotomy.CSP.CrucialInstances

/-! # All compatible weakenings under an actual injective variable embedding

Unused global carriers are required to be nonempty. Restricting actual
global assignments then maps onto all local assignments. A global weaker
predicate is pulled back by its actual assignment image; its support lies
inside the embedded source scope. Thus no unsupported scope implication
or arbitrary-variable normalization oracle is used.
-/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Algebra

variable {I X : Type} [Fintype I] {A : X→Type} {r : ℕ}
    (parent : I→X) [∀ x,Nonempty (A x)]

def restrictAssignment (a : ∀ x,A x) : ∀ i,A (parent i) := fun i => a (parent i)

theorem restrictAssignment_surjective (hinj : Function.Injective parent) :
    Function.Surjective (restrictAssignment (A := A) parent) := by
  let c : Constraint X A := {
    Index := I
    enumeration := inferInstance
    scope := parent
    relation := Set.univ
  }
  intro b
  obtain ⟨a,ha⟩ := c.exists_assignment_realizing hinj b
  exact ⟨a,funext ha⟩

def restrictAssignmentHom (w : ∀ x,(Fin r→A x)→A x) :
    OperationHom (Relations.productOperation w)
      (Relations.productOperation (fun i => w (parent i))) where
  toFun := restrictAssignment parent
  map_operation := fun _ => rfl

theorem weakerThan_pushForward_of_injective
    (hinj : Function.Injective parent)
    (c d : Constraint I (fun i => A (parent i))) (hweak : d.WeakerThan c) :
    (d.pushForward parent).WeakerThan (c.pushForward parent) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro x ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hweak.1.1 ⟨i,rfl⟩
    exact ⟨j,congrArg parent hj⟩
  · intro a ha
    change c.Satisfies (restrictAssignment parent a) at ha
    change d.Satisfies (restrictAssignment parent a)
    exact hweak.1.2 ha
  · intro hback
    apply hweak.2
    intro b hb
    obtain ⟨a,ha⟩ := restrictAssignment_surjective parent hinj b
    have hda : (d.pushForward parent).Satisfies a := by
      change d.Satisfies (restrictAssignment parent a)
      rwa [ha]
    have hca := hback hda
    change c.Satisfies (restrictAssignment parent a) at hca
    rwa [ha] at hca

theorem allWeaker_pushForward_iff
    (hinj : Function.Injective parent)
    (c : Constraint I (fun i => A (parent i))) (hfull : Function.Surjective c.scope)
    (w : ∀ x,(Fin r→A x)→A x) (a : ∀ x,A x) :
    a∈(c.pushForward parent).allWeaker w ↔
      restrictAssignment parent a∈c.allWeaker (fun i => w (parent i)) := by
  constructor
  · intro ha d hd hweak
    exact ha (d.pushForward parent) (d.pushForward_compatible parent w hd)
      (weakerThan_pushForward_of_injective parent hinj c d hweak)
  · intro ha d hd hweak
    let image := restrictAssignment parent '' d.predicate
    let pulled : Constraint I (fun i => A (parent i)) := {
      Index := I
      enumeration := inferInstance
      scope := id
      relation := image
    }
    have hlocal : pulled.Compatible (fun i => w (parent i)) :=
      (restrictAssignmentHom parent w).image_isSubuniverse (predicate_closed hd)
    have hlocalWeak : pulled.WeakerThan c := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro i _
        exact hfull i
      · intro b hb
        obtain ⟨g,hg⟩ := restrictAssignment_surjective parent hinj b
        have hcg : (c.pushForward parent).Satisfies g := by
          change c.Satisfies (restrictAssignment parent g)
          rwa [hg]
        exact ⟨g,hweak.1.2 hcg,hg⟩
      · intro hback
        apply hweak.2
        intro g hg
        have hlg : pulled.Satisfies (restrictAssignment parent g) := ⟨g,hg,rfl⟩
        exact hback hlg
    obtain ⟨g,hg,hga⟩ := ha pulled hlocal hlocalWeak
    apply (d.satisfies_congr_on_scope (a := g) (b := a) ?_).mp hg
    intro j
    obtain ⟨i,hi⟩ := hweak.1.1 ⟨j,rfl⟩
    change parent (c.scope i)=d.scope j at hi
    rw [←hi]
    exact congrFun hga (c.scope i)

end ImpDichotomy.CSP.Heterogeneous.Constraint
