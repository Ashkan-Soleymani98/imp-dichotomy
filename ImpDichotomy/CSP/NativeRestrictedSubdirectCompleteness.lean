import ImpDichotomy.CSP.NativeRestrictedSubdirectReadback
import ImpDichotomy.CSP.NativeCopiedCoverDomains

/-!
# Exact subdirectness on actual smaller native carriers

Physical smaller-domain solutions and literal nested-subtype solutions
give the same coordinate witnesses. A copied presentation restricted to
smaller parent domains therefore supplies the precise physical body
subdirectness required by the three-copy theorem.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Relations

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {m : ℕ} {A : X → Finset D}

theorem System.toScoped_withDomains_hasSubdirectSolutions_iff
    (P : System X (fun x => (A x : Set D)) m) (B : X → Finset D)
    (hBA : ∀ x,B x⊆A x) :
    (P.toScoped.withDomains B).HasSubdirectSolutions ↔
      IsSubdirectRelation (P.restrictDomains (fun x => {a | a.val∈B x})).Solutions := by
  constructor
  · intro hsub x a
    obtain ⟨row,hrow,hx⟩ := P.restrictedSolutions_subdirect_of_toScoped B hBA hsub x a.val a.property
    exact ⟨fun y => ⟨row y,hrow.2 y⟩,hrow.1,Subtype.ext hx⟩
  · intro hsub x a ha
    let a' : {b : (A x.val : Set D) | b.val∈B x.val} := ⟨⟨a,hBA x.val ha⟩,ha⟩
    obtain ⟨row,hrow,hx⟩ := hsub x.val a'
    let old : ∀ y,(A y : Set D) := fun y => (row y).val
    have hold := (P.toScoped_solution_iff old).mpr hrow
    refine ⟨P.toScopedAssignment old,⟨fun y => (row y.val).property,hold.2⟩,?_⟩
    exact congrArg (fun b => b.val.val) hx

end ImpDichotomy.CSP.Heterogeneous

namespace ImpDichotomy.CSP.OrbitCover.Presentation

open Heterogeneous Relations

variable {D X I : Type} {Γ : Language D} {P : Instance Γ X} {boundary : I → X}

theorem domainSystem_restricted_subdirect
    (C : Presentation P boundary) (A B : Domains X D) (hBA : ∀ x,B x⊆A x)
    (hsub : IsSubdirectRelation (C.domainSystem B).Solutions) :
    IsSubdirectRelation ((C.domainSystem A).restrictDomains
      (fun y => {a | a.val∈B (C.parent y)})).Solutions := by
  intro y a
  obtain ⟨row,hrow,hy⟩ := hsub y ⟨a.val.val,a.property⟩
  refine ⟨fun z => ⟨⟨(row z).val,hBA (C.parent z) (row z).property⟩,(row z).property⟩,hrow,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  have hy' : (row y).val=a.val.val := congrArg Subtype.val hy
  exact hy'

theorem domainSystem_withDomains_hasSubdirectSolutions
    (C : Presentation P boundary) [Fintype C.carrier] [DecidableEq C.carrier]
    [Fintype D] [DecidableEq D] (A B : Domains X D) (hBA : ∀ x,B x⊆A x)
    (hsub : IsSubdirectRelation (C.domainSystem B).Solutions) :
    ((C.domainSystem A).toScoped.withDomains (fun y => B (C.parent y))).HasSubdirectSolutions :=
  ((C.domainSystem A).toScoped_withDomains_hasSubdirectSolutions_iff
    (fun y => B (C.parent y)) (fun y => hBA (C.parent y))).mpr
      (C.domainSystem_restricted_subdirect A B hBA hsub)

end ImpDichotomy.CSP.OrbitCover.Presentation
