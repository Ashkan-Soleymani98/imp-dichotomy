import ImpDichotomy.CSP.ScopedComponentNativeReadback

/-!
# Native cycle and linkedness guards read back to literal scoped domains

A one-step native cycle through one physical scope position supplies its
actual unary table support. Native/scoped linkedness agree through the
already checked exact physical value-component path correspondence.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {n r : ℕ} {w : (Fin r→D)→D}

theorem oneConsistent_of_domainSystem_pathCycle (P : ScopedInstance (Fin n) D)
    (A : ClosedDomains (X := Fin n) w) (hcycle : (P.domainSystem A).IsPathCycleConsistent) :
    (P.withDomains A.domains).IsOneConsistent := by
  intro c hc i a ha
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
  let x : P.vars := ⟨i.val,P.scopes_subset _ (List.get_mem _ _) i.property⟩
  let a' : (A.domains x.val : Set D) := ⟨a,ha⟩
  have hs := hcycle x a' (Heterogeneous.ConstraintPath.step (P := P.domainSystem A) j i i)
  obtain ⟨t,ht,hcoherent,hti,hti'⟩ := hs
  exact ⟨fun q=>(t q).val,ht,fun q=>(t q).property,congrArg Subtype.val hti⟩

theorem domainSystem_linked_iff_scoped (P : ScopedInstance (Fin n) D)
    (A : ClosedDomains (X := Fin n) w) :
    (P.domainSystem A).IsLinked ↔ (P.withDomains A.domains).IsLinked := by
  constructor
  · intro h root hroot a ha b hb
    have hvars : root∈P.vars := by
      obtain ⟨c,hc,hrootc⟩ := hroot
      exact P.scopes_subset c hc hrootc
    let x : P.vars := ⟨root,hvars⟩
    have hx : (P.domainSystem A).Occurs x := (P.domainSystem_occurs_iff A x).mpr hroot
    exact P.native_linkedPairs_valueConnected A (h x hx ⟨a,ha⟩ ⟨b,hb⟩)
  · intro h x hx a b
    apply P.domainSystem_linkedPairs_of_valueConnected A a b
    exact h x.val ((P.domainSystem_occurs_iff A x).mp hx) a.val a.property b.val b.property

end ImpDichotomy.CSP.ScopedInstance
