import ImpDichotomy.CSP.CopiedCoverSolutions
import ImpDichotomy.CSP.CongruenceIntersectionBridges

/-!
# The literal three-congruence Upsilon template of source9.11

The language has three actual binary congruence tables.  The instance
contains c(x1,x), d(x2,x), e(x2,x) on three distinct variable names.
Its exact solutions, preserving operation, constant solutions, identity
presentation, and reduced boundary relation are all constructed.
-/

namespace ImpDichotomy.CSP.CongruenceMerge

open Algebra Relations OrbitCover

variable {D : Type} [Fintype D] {k : ℕ} {w : (Fin k → D) → D}

def symbolCongruence (c d e : OperationCongruence w) (r : Fin 3) : OperationCongruence w := ![c, d, e] r

noncomputable def language (c d e : OperationCongruence w) : Language D := by
  classical
  exact {
    relationCount := 3
    arity := fun _ => 2
    table := fun r => Finset.univ.filter (fun a => (symbolCongruence c d e r).setoid.r (a 0) (a 1))
  }

@[simp] theorem mem_table (c d e : OperationCongruence w) (r : Fin 3) (a : Fin 2 → D) :
    a ∈ (language c d e).table r ↔ (symbolCongruence c d e r).setoid.r (a 0) (a 1) := by
  classical
  simp [language]

def scope (r : Fin 3) : Fin 2 → Fin 3 := ![![0, 2], ![1, 2], ![1, 2]] r

noncomputable def atom (c d e : OperationCongruence w) (r : Fin 3) : Constraint (language c d e) (Fin 3) :=
  ⟨r, scope r⟩

noncomputable def problem (c d e : OperationCongruence w) : Instance (language c d e) (Fin 3) :=
  ⟨[atom c d e 0, atom c d e 1, atom c d e 2]⟩

theorem solutions_iff (c d e : OperationCongruence w) (a : Fin 3 → D) :
    a ∈ (problem c d e).Solutions ↔ c.setoid.r (a 0) (a 2) ∧
      d.setoid.r (a 1) (a 2) ∧ e.setoid.r (a 1) (a 2) := by
  classical
  simp [problem, Instance.Solutions, Constraint.Satisfied, atom, language, symbolCongruence, scope,
    Function.comp_def]

theorem constant_solution (c d e : OperationCongruence w) (a : D) :
    (fun _ => a) ∈ (problem c d e).Solutions :=
  (solutions_iff c d e _).mpr ⟨c.setoid.refl a, d.setoid.refl a, e.setoid.refl a⟩

theorem preserves (c d e : OperationCongruence w) : Preserves (language c d e) w := by
  intro r rows hrows
  apply (mem_table c d e r _).mpr
  exact (symbolCongruence c d e r).compatible (fun q => rows q (0 : Fin 2)) (fun q => rows q (1 : Fin 2))
    (fun q => (mem_table c d e r _).mp (hrows q))

def boundary : Fin 2 → Fin 3 := ![0, 1]

theorem boundary_injective : Function.Injective boundary := by decide

noncomputable def originalPresentation (c d e : OperationCongruence w) :
    Presentation (problem c d e) boundary where
  carrier := Fin 3
  finite := inferInstance
  problem := problem c d e
  parent := id
  free := boundary
  parent_free := fun _ => rfl
  constraint_parent := by
    intro a ha
    have heq : a.renameVariables id = a := by cases a; rfl
    rwa [heq]

theorem originalPresentation_relation (c d e : OperationCongruence w) (B : Finset D) :
    (originalPresentation c d e).relation (fun _ => B) =
      {a : Fin 2 → ↥B | ∃ z ∈ B, c.setoid.r (a 0).val z ∧
        d.setoid.r (a 1).val z ∧ e.setoid.r (a 1).val z} := by
  ext a
  change (∃ s : Fin 3 → D, s ∈ (problem c d e).Solutions ∧
    (∀ x, s x ∈ B) ∧ ∀ i, s (boundary i) = (a i).val) ↔ _
  constructor
  · rintro ⟨s, hs, hB, hfree⟩
    have h := (solutions_iff c d e s).mp hs
    have h₀ : s 0 = (a 0).val := hfree 0
    have h₁ : s 1 = (a 1).val := hfree 1
    exact ⟨s 2, hB 2, h₀ ▸ h.1, h₁ ▸ h.2.1, h₁ ▸ h.2.2⟩
  · rintro ⟨z, hz, hc, hd, he⟩
    refine ⟨![(a 0).val, (a 1).val, z], (solutions_iff c d e _).mpr ⟨hc, hd, he⟩, ?_, ?_⟩
    · intro x
      fin_cases x
      · exact (a 0).property
      · exact (a 1).property
      · exact hz
    · intro i
      fin_cases i <;> rfl

theorem copied_constant_solution (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) (a : D) :
    (fun _ => a) ∈ C.problem.Solutions := C.constant_solution (constant_solution c d e) a

theorem copied_subdirect (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) : IsSubdirectRelation C.problem.Solutions :=
  C.subdirect_of_constants (constant_solution c d e)

theorem copied_preserved (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) :
    IsSubuniverse (Relations.productOperation (fun _ : C.carrier => w)) C.problem.Solutions :=
  Instance.solutions_subuniverse (preserves c d e)

end ImpDichotomy.CSP.CongruenceMerge
