import ImpDichotomy.CSP.NativeNamedInstances
import ImpDichotomy.CSP.KeyCoverFamilies

/-! # Actual original solutions pull back to every copied-cover presentation -/

namespace ImpDichotomy.CSP.OrbitCover.Presentation

open Algebra Relations

variable {D X I : Type} {Γ : Language D} {P : Instance Γ X} {boundary : I → X}

theorem solution_pullback (C : Presentation P boundary) {a : X → D} (ha : a ∈ P.Solutions) :
    (a ∘ C.parent) ∈ C.problem.Solutions := by
  intro c hc
  exact ha (c.renameVariables C.parent) (C.constraint_parent c hc)

theorem relation_contains_original (C : Presentation P boundary) (domains : Domains X D)
    {b : ∀ i, ↥(domains (boundary i))} {a : X → D}
    (ha : a ∈ P.Solutions) (hdomains : Respects domains a) (hboundary : ∀ i, a (boundary i) = (b i).val) :
    b ∈ C.relation domains := by
  refine ⟨a ∘ C.parent, C.solution_pullback ha, (fun y => hdomains (C.parent y)), ?_⟩
  intro i
  change a (C.parent (C.free i)) = (b i).val
  rw [C.parent_free]
  exact hboundary i

theorem constant_solution (C : Presentation P boundary)
    (hP : ∀ d : D, (fun _ => d) ∈ P.Solutions) (d : D) :
    (fun _ => d) ∈ C.problem.Solutions := C.solution_pullback (hP d)

theorem subdirect_of_constants (C : Presentation P boundary)
    (hP : ∀ d : D, (fun _ => d) ∈ P.Solutions) :
    IsSubdirectRelation C.problem.Solutions :=
  fun _ d => ⟨fun _ => d, C.constant_solution hP d, rfl⟩

theorem native_subdirect_of_constants (C : Presentation P boundary)
    (hP : ∀ d : D, (fun _ => d) ∈ P.Solutions) :
    IsSubdirectRelation C.problem.toHeterogeneous.Solutions := by
  rw [C.problem.toHeterogeneous_solutions]
  exact C.subdirect_of_constants hP

end ImpDichotomy.CSP.OrbitCover.Presentation
