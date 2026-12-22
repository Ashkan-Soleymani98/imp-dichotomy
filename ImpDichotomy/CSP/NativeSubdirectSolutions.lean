import ImpDichotomy.CSP.NativeScopedSystems
import ImpDichotomy.CSP.ScopedDomainSystems
import ImpDichotomy.CSP.ActiveLinkedDomains
import ImpDichotomy.CSP.ScopedSubdirectSolutions

/-! # Actual subdirect solutions and linked-component restrictions

An actual full solution follows every actual constraint path. A subdirect
solution set therefore remains subdirect inside a linked component: for
an occurring coordinate take its specified value's solution, and for an
unused coordinate update a solution in the chosen component. This keeps
unused variables explicit and does not assume simultaneous pinning.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m : ℕ} {P : System X A m}

theorem System.pathCycle_of_subdirect_solutions (hP : IsSubdirectRelation P.Solutions) :
    P.IsPathCycleConsistent := by
  intro x a path
  obtain ⟨φ, hφ, hx⟩ := hP x a
  simpa only [hx] using path.supports_solution hφ

theorem System.solution_update_of_not_occurs [DecidableEq X]
    {φ : ∀ x, A x} (hφ : φ ∈ P.Solutions) {x : X} (hx : ¬P.Occurs x) (a : A x) :
    Function.update φ x a ∈ P.Solutions := by
  intro j
  have heq : (fun i => Function.update φ x a ((P.constraint j).scope i)) =
      fun i => φ ((P.constraint j).scope i) := by
    funext i
    have hne : (P.constraint j).scope i ≠ x := fun h => hx ⟨⟨⟨j, i⟩, h⟩⟩
    simp only [Function.update_of_ne hne]
  change (fun i => Function.update φ x a ((P.constraint j).scope i)) ∈ _
  rw [heq]
  exact hφ j

theorem System.solution_mem_activeLinkedDomain
    (hpaths : ∀ {y z}, P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {φ : ∀ x, A x} (hφ : φ ∈ P.Solutions)
    (x : X) (c : A x) {y : X} (hy : P.Occurs y)
    (hcy : φ y ∈ P.activeLinkedDomain x c y) :
    ∀ z, φ z ∈ P.activeLinkedDomain x c z := by
  intro z
  classical
  by_cases hz : P.Occurs z
  · rw [P.activeLinkedDomain_of_occurs x c hz]
    rw [P.activeLinkedDomain_of_occurs x c hy] at hcy
    obtain ⟨path⟩ := hpaths hy hz
    exact P.linkedPairs_trans hcy (P.solution_mem_linkedDomain hφ path)
  · simp only [System.activeLinkedDomain, if_neg hz, Set.mem_univ]

theorem System.activeLinkedDomain_subdirect_solutions
    (hP : IsSubdirectRelation P.Solutions)
    (hpaths : ∀ {y z}, P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : X} (hx : P.Occurs x) (c : A x) :
    IsSubdirectRelation (P.restrictDomains (P.activeLinkedDomain x c)).Solutions := by
  classical
  intro y a
  by_cases hy : P.Occurs y
  · obtain ⟨φ, hφ, hφy⟩ := hP y a.val
    have hC : ∀ z, φ z ∈ P.activeLinkedDomain x c z :=
      P.solution_mem_activeLinkedDomain hpaths hφ x c hy (hφy.symm ▸ a.property)
    exact ⟨fun z => ⟨φ z, hC z⟩, hφ, Subtype.ext hφy⟩
  · obtain ⟨φ, hφ, hφx⟩ := hP x c
    let ψ := Function.update φ y a.val
    have hψ : ψ ∈ P.Solutions := P.solution_update_of_not_occurs hφ hy a.val
    have hψx : ψ x = c := by
      have hxy : x ≠ y := fun h => hy (h ▸ hx)
      simpa only [ψ, Function.update_of_ne hxy] using hφx
    have hC : ∀ z, ψ z ∈ P.activeLinkedDomain x c z :=
      P.solution_mem_activeLinkedDomain hpaths hψ x c hx (by
        rw [hψx, P.activeLinkedDomain_of_occurs x c hx]
        exact P.mem_linkedDomain_self x c)
    exact ⟨fun z => ⟨ψ z, hC z⟩, hψ, Subtype.ext (by simp [ψ])⟩

theorem System.IsCrucial.activeLinkedDomain_subdirect_solutions
    [∀ j, DecidableEq (P.constraint j).Index]
    {r : ℕ} {w : ∀ x, (Fin r → A x) → A x} {D : ∀ x, Set (A x)}
    (hcr : P.IsCrucial w D) (hP : IsSubdirectRelation P.Solutions)
    {x : X} (hx : P.Occurs x) (c : A x) :
    IsSubdirectRelation (P.restrictDomains (P.activeLinkedDomain x c)).Solutions :=
  P.activeLinkedDomain_subdirect_solutions hP (fun hy hz => hcr.path_between_occurring hy hz) hx c

section FiniteScoped

variable {D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {B : X → Finset D}

theorem System.toScoped_hasSubdirectSolutions_iff
    (Q : System X (fun x => (B x : Set D)) m) :
    Q.toScoped.HasSubdirectSolutions ↔ IsSubdirectRelation Q.Solutions := by
  constructor
  · intro hQ x a
    obtain ⟨φ, hφ, hx⟩ := hQ ⟨x, Finset.mem_univ _⟩ a.val a.property
    let ψ : ∀ x, (B x : Set D) := fun z => ⟨φ ⟨z, Finset.mem_univ _⟩, hφ.1 _⟩
    exact ⟨ψ, (Q.toScoped_solution_iff ψ).mp hφ, Subtype.ext hx⟩
  · intro hQ x a ha
    obtain ⟨φ, hφ, hx⟩ := hQ x.val ⟨a, ha⟩
    exact ⟨_, (Q.toScoped_solution_iff φ).mpr hφ, congrArg Subtype.val hx⟩

end FiniteScoped

end ImpDichotomy.CSP.Heterogeneous

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous Relations

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D}

theorem domainSystem_subdirect_solutions_iff (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) :
    IsSubdirectRelation (P.domainSystem A).Solutions ↔
      (P.withDomains A.domains).HasSubdirectSolutions := by
  constructor
  · intro hP x a ha
    obtain ⟨φ, hφ, hx⟩ := hP x ⟨a, ha⟩
    exact ⟨_, (P.domainSystem_solutions_iff A φ).mp hφ, congrArg Subtype.val hx⟩
  · intro hP x a
    obtain ⟨φ, hφ, hx⟩ := hP x a.val a.property
    let ψ : ∀ x : P.vars, (A.domains x.val : Set D) := fun z => ⟨φ z, hφ.1 z⟩
    exact ⟨ψ, (P.domainSystem_solutions_iff A ψ).mpr hφ, Subtype.ext hx⟩

end ImpDichotomy.CSP.ScopedInstance
