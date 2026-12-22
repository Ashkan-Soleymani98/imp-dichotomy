import ImpDichotomy.CSP.NativeScopedRestrictions
import ImpDichotomy.CSP.NativeSubdirectSolutions

/-! # Exact native row witnesses from restricted physical subdirectness -/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {m : ℕ} {A : X → Finset D}

theorem System.restrictedSolutions_subdirect_of_toScoped
    (P : System X (fun x => (A x : Set D)) m) (B : X → Finset D)
    (hBA : ∀ x,B x⊆A x) (hsub : (P.toScoped.withDomains B).HasSubdirectSolutions)
    (x : X) (a : (A x : Set D)) (ha : a.val∈B x) :
    ∃ row∈P.restrictedSolutions (fun y => {b : (A y : Set D) | b.val∈B y}),row x=a := by
  obtain ⟨φ,hφ,hφx⟩ := hsub ⟨x,Finset.mem_univ _⟩ a.val ha
  let row : ∀ y,(A y : Set D) := fun y =>
    ⟨φ ⟨y,Finset.mem_univ _⟩,hBA y (hφ.1 ⟨y,Finset.mem_univ _⟩)⟩
  have hrow : row∈P.Solutions := by
    apply (P.toScoped_solution_iff row).mp
    exact ⟨fun y => (row y.val).property,hφ.2⟩
  exact ⟨row,⟨hrow,fun y => hφ.1 ⟨y,Finset.mem_univ _⟩⟩,Subtype.ext hφx⟩

end ImpDichotomy.CSP.Heterogeneous
