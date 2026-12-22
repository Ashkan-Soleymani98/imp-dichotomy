import ImpDichotomy.CSP.NativeKeyCoverFamilies

/-!
# Actual native domain systems for copied presentations

Every copied constraint is the named table in the given presentation,
restricted to its parent's specified finite domain.  Original solution
witnesses pull back to these systems.  Consequently an original
subdirect solution relation makes every concrete copied cover subdirect;
no extension witness or subdirect-cover principle is supplied.
-/

namespace ImpDichotomy.CSP.OrbitCover.Presentation

open Algebra Relations Heterogeneous

variable {D X I : Type} {Γ : Language D} {P : Instance Γ X} {boundary : I → X}

def domainSystem (C : Presentation P boundary) (domains : Domains X D) :=
  C.problem.toHeterogeneous.restrictDomains (fun y => (domains (C.parent y) : Set D))

theorem domainSystem_solution_iff (C : Presentation P boundary) (domains : Domains X D)
    (a : ∀ y, (domains (C.parent y) : Set D)) :
    a ∈ (C.domainSystem domains).Solutions ↔ (fun y => (a y).val) ∈ C.problem.Solutions := by
  change (fun y => (a y).val) ∈ C.problem.toHeterogeneous.Solutions ↔ _
  rw [Instance.toHeterogeneous_solutions]

theorem domainSystem_preserved {k : ℕ} (C : Presentation P boundary) (domains : Domains X D)
    {w : (Fin k → D) → D} (hΓ : Preserves Γ w)
    (hD : ∀ x, IsSubuniverse w (domains x : Set D)) :
    (C.domainSystem domains).PreservedBy
      (fun y => restrictedOperation (hD (C.parent y))) := by
  exact System.restrictDomains_preserved (P := C.problem.toHeterogeneous) (w := fun _ => w)
    (C.problem.toHeterogeneous_compatible hΓ)
    (fun y => hD (C.parent y))

theorem domainSystem_subdirect (C : Presentation P boundary) (domains : Domains X D)
    (hsub : IsSubdirectRelation
      (P.toHeterogeneous.restrictDomains (fun x => (domains x : Set D))).Solutions) :
    IsSubdirectRelation (C.domainSystem domains).Solutions := by
  intro y b
  obtain ⟨a, ha, hay⟩ := hsub (C.parent y) b
  have haP : (fun x => (a x).val) ∈ P.Solutions := by
    change (fun x => (a x).val) ∈ P.toHeterogeneous.Solutions at ha
    rwa [P.toHeterogeneous_solutions] at ha
  refine ⟨fun z => a (C.parent z), (C.domainSystem_solution_iff domains _).mpr ?_, hay⟩
  exact C.solution_pullback haP

end ImpDichotomy.CSP.OrbitCover.Presentation

namespace ImpDichotomy.CSP.Heterogeneous.System

open Algebra Relations

variable {X D : Type} [Fintype D] {E : X → Finset D} {m : ℕ}

theorem named_restriction_subdirect
    (P : System X (fun x => (E x : Set D)) m) (G : Domains X D)
    (hGE : ∀ x, G x ⊆ E x)
    (hsub : IsSubdirectRelation (P.restrictDomains (fun x => {a | a.val ∈ G x})).Solutions) :
    IsSubdirectRelation
      (P.namedInstance.toHeterogeneous.restrictDomains (fun x => (G x : Set D))).Solutions := by
  intro x b
  let b' : {a : (E x : Set D) | a.val ∈ G x} := ⟨⟨b.val, hGE x b.property⟩, b.property⟩
  obtain ⟨a, ha, hax⟩ := hsub x b'
  have hasol : (fun y => (a y).val) ∈ P.Solutions := ha
  have hanamed : (fun y => (a y).val.val) ∈ P.namedInstance.Solutions :=
    (P.namedInstance_solution_iff (fun y => (a y).val)).mpr hasol
  refine ⟨fun y => ⟨(a y).val.val, (a y).property⟩, ?_, ?_⟩
  · change (fun y => (a y).val.val) ∈ P.namedInstance.toHeterogeneous.Solutions
    rwa [P.namedInstance.toHeterogeneous_solutions]
  · apply Subtype.ext
    exact congrArg (fun a => a.val.val) hax

theorem named_cover_restriction_subdirect
    {I : Type} (P : System X (fun x => (E x : Set D)) m) (G : Domains X D)
    (hGE : ∀ x, G x ⊆ E x) {boundary : I → X}
    (C : OrbitCover.Presentation P.namedInstance boundary)
    (hsub : IsSubdirectRelation (P.restrictDomains (fun x => {a | a.val ∈ G x})).Solutions) :
    IsSubdirectRelation (C.domainSystem G).Solutions :=
  C.domainSystem_subdirect G (P.named_restriction_subdirect G hGE hsub)

end ImpDichotomy.CSP.Heterogeneous.System
