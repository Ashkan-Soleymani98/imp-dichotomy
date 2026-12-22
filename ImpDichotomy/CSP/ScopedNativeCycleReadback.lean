import ImpDichotomy.CSP.ScopedNativeLinkedReadback
import ImpDichotomy.CSP.ScopedLinkProjections

/-!
# Native path-cycle consistency implies the exact scoped cycle property

Every actual coded physical link is lifted to a native step with explicit
endpoint transports. Concatenation preserves its supporting rows. Thus the
native certificate proves cycles of the literal scoped instance, including
the same ambient declarations and its untouched nullary constraints.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra Heterogeneous Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n r : ℕ} {w : (Fin r→D)→D}

theorem exists_domainSystem_path_for_coded_link (P : ScopedInstance (Fin n) D)
    (A : ClosedDomains (X := Fin n) w) {x y : P.vars} (link : ConstraintLink P.codedInstance x y) :
    ∃path : Heterogeneous.ConstraintPath (P.domainSystem A) x y,
      ∀a : (A.domains x.val : Set D),∀b : (A.domains y.val : Set D),
        path.Supports a b → link.Supports (P.withDomains A.domains).codedDomains a.val b.val := by
  rcases link with ⟨c,hc,first,last,hfirst,hlast⟩
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
  let i := (finiteScopeIndex (P.constraints.get j).scope).symm first
  let i' := (finiteScopeIndex (P.constraints.get j).scope).symm last
  have ei : ((P.domainSystem A).constraint j).scope i=x := hfirst
  have ei' : ((P.domainSystem A).constraint j).scope i'=y := hlast
  refine ⟨(Heterogeneous.ConstraintPath.transport (P := P.domainSystem A) ei.symm).append
    ((Heterogeneous.ConstraintPath.step (P := P.domainSystem A) j i i').append
      (Heterogeneous.ConstraintPath.transport (P := P.domainSystem A) ei')),?_⟩
  intro a b hab
  obtain ⟨a',ha',b',⟨t,ht,hcoherent,hti,hti'⟩,hb'⟩ := hab
  apply ((P.withDomains A.domains).codedLink_supports_iff j first last hfirst hlast a.val b.val).mpr
  apply (ScopedConstraint.mem_binaryProjection _ A.domains i i' a.val b.val).mpr
  refine ⟨fun q=>(t q).val,ht,fun q=>(t q).property,?_,?_⟩
  · have hcast := Heterogeneous.castValue_subtype_val
      (A := fun x : P.vars=>A.domains x.val) ei.symm a
    exact (congrArg Subtype.val hti).trans ((congrArg Subtype.val ha').symm.trans hcast)
  · have hcast := Heterogeneous.castValue_subtype_val
      (A := fun x : P.vars=>A.domains x.val) ei' b'
    exact (congrArg Subtype.val hti').trans (hcast.symm.trans (congrArg Subtype.val hb'))

theorem exists_domainSystem_path_for_coded_path (P : ScopedInstance (Fin n) D)
    (A : ClosedDomains (X := Fin n) w) {x y : P.vars} (path : CSP.ConstraintPath P.codedInstance x y) :
    ∃native : Heterogeneous.ConstraintPath (P.domainSystem A) x y,
      ∀a : (A.domains x.val : Set D),∀b : (A.domains y.val : Set D),
        native.Supports a b → path.Supports (P.withDomains A.domains).codedDomains a.val b.val := by
  induction path with
  | nil x =>
    refine ⟨.nil x,?_⟩
    intro a b hab
    exact ⟨congrArg Subtype.val hab,a.property⟩
  | cons link rest ih =>
    obtain ⟨p,hp⟩ := P.exists_domainSystem_path_for_coded_link A link
    obtain ⟨q,hq⟩ := ih
    refine ⟨p.append q,?_⟩
    intro a b hab
    obtain ⟨c,hac,hcb⟩ := hab
    exact ⟨c.val,hp a c hac,hq c b hcb⟩

theorem cycleConsistent_of_domainSystem_pathCycle (P : ScopedInstance (Fin n) D)
    (A : ClosedDomains (X := Fin n) w) (hcycle : (P.domainSystem A).IsPathCycleConsistent) :
    (P.withDomains A.domains).IsCycleConsistent := by
  refine ⟨((P.withDomains A.domains).coded_oneConsistent_iff).mpr
    (P.oneConsistent_of_domainSystem_pathCycle A hcycle),?_⟩
  intro x a ha path
  obtain ⟨native,hnative⟩ := P.exists_domainSystem_path_for_coded_path A path
  let a' : (A.domains x.val : Set D) := ⟨a,ha⟩
  exact hnative a' a' (hcycle x a' native)

end ImpDichotomy.CSP.ScopedInstance
