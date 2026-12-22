import ImpDichotomy.CSP.FiniteRelativeDomains

/-! # Actual native solution relations on smaller literal domain carriers -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra ScopedInstance Relations

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

namespace System

variable (U : System X (fun x => (A x : Set D)) m)
    (E : ClosedDomains (X := X) w) (hEA : ∀ x,E.domains x⊆A x)

def currentInclusion (U : System X (fun x => (A x : Set D)) m)
    (E : ClosedDomains (X := X) w) (hEA : ∀ x,E.domains x⊆A x)
    (row : ∀ x,(E.domains x : Set D)) : ∀ x,(A x : Set D) :=
  fun x => ⟨(row x).val,hEA x (row x).property⟩

def currentRelation (U : System X (fun x => (A x : Set D)) m)
    (E : ClosedDomains (X := X) w) (hEA : ∀ x,E.domains x⊆A x) :
    Set (∀ x,(E.domains x : Set D)) :=
  {row | U.currentInclusion E hEA row∈U.Solutions}

theorem currentRelation_closed
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x))) :
    IsSubuniverse (productOperation (fun x => E.operation x)) (U.currentRelation E hEA) := by
  intro rows hrows
  exact System.solutions_closed hU (fun q => U.currentInclusion E hEA (rows q)) hrows

theorem currentRelation_subdirect
    (hsub : (U.toScoped.withDomains E.domains).HasSubdirectSolutions) :
    IsSubdirectRelation (U.currentRelation E hEA) := by
  intro x a
  obtain ⟨φ,hφ,hφx⟩ := hsub ⟨x,Finset.mem_univ _⟩ a.val a.property
  let row : ∀ q,(E.domains q : Set D) := fun q => ⟨φ ⟨q,Finset.mem_univ _⟩,hφ.1 _⟩
  have hrow : row∈U.currentRelation E hEA := by
    apply (U.toScoped_solution_iff (U.currentInclusion E hEA row)).mp
    exact ⟨fun q => (U.currentInclusion E hEA row q.val).property,hφ.2⟩
  exact ⟨row,hrow,Subtype.ext hφx⟩

theorem currentRelation_of_native_row
    (u : ∀ x,(A x : Set D)) (hu : u∈U.Solutions) (huE : ∀ x,(u x).val∈E.domains x) :
    (fun x => (⟨(u x).val,huE x⟩ : (E.domains x : Set D)))∈U.currentRelation E hEA := by
  have heq : U.currentInclusion E hEA (fun x => ⟨(u x).val,huE x⟩)=u := by
    funext x
    exact Subtype.ext rfl
  change U.currentInclusion E hEA _∈U.Solutions
  rw [heq]
  exact hu

theorem currentRelation_toScoped_restricted
    (B : ClosedDomains (X := X) w)
    (row : ∀ x,(E.domains x : Set D)) (hrow : row∈U.currentRelation E hEA)
    (hrowB : ∀ x,(row x).val∈B.domains x) :
    U.toScopedAssignment (U.currentInclusion E hEA row)∈(U.toScoped.withDomains B.domains).Solutions :=
  ⟨fun x => hrowB x.val,((U.toScoped_solution_iff _).mpr hrow).2⟩

end System
end ImpDichotomy.CSP.Heterogeneous
