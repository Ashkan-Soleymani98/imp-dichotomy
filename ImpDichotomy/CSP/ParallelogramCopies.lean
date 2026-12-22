import ImpDichotomy.CSP.FreeBoundarySubstitution
import ImpDichotomy.CSP.ParallelogramExtension

/-!
# The actual three-copy pp gadget for the parallelogram extension

The three original copies use respectively the two mixed boundaries and
the all-auxiliary boundary.  Every internal variable is independently
fresh.  Exactly three renamed original constraint lists are used.  The
projected relation is proved equal to the explicit three-corner extension,
so failure of the parallelogram property gives an actual larger copied
cover, as required in source 9.5/9.9.
-/

namespace ImpDichotomy.CSP.OrbitCover.ParallelogramCopies

open Relations

variable {D Y I : Type} {Γ : Language D} {P₀ : Instance Γ Y} {boundary : I → Y}

private def newParent (boundary : I → Y) : I ⊕ I → Y := Sum.elim boundary boundary

private def pattern (S : Set I) [DecidablePred (fun i => i ∈ S)] (r : Fin 3) (i : I) : I ⊕ I :=
  if r = 0 then (if i ∈ S then .inl i else .inr i)
  else if r = 1 then (if i ∈ S then .inr i else .inl i)
  else .inr i

private theorem pattern_parent (S : Set I) [DecidablePred (fun i => i ∈ S)] (r : Fin 3) (i : I) :
    newParent boundary (pattern S r i) = boundary i := by
  unfold pattern
  split_ifs <;> rfl

noncomputable def copy [Finite I] (C : Presentation P₀ boundary) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] (r : Fin 3) : Presentation P₀ (newParent boundary) :=
  BoundarySubstitution.presentation C (pattern S r) (newParent boundary) (pattern_parent S r)

noncomputable def combined [Finite I] (C : Presentation P₀ boundary) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] : Presentation P₀ (newParent boundary) :=
  FiniteFamily.presentation (copy C S)

noncomputable def presentation [Finite I] (C : Presentation P₀ boundary) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] : Presentation P₀ boundary where
  carrier := (combined C S).carrier
  finite := (combined C S).finite
  problem := (combined C S).problem
  parent := (combined C S).parent
  free := fun i => (combined C S).free (.inl i)
  parent_free := fun i => (combined C S).parent_free (.inl i)
  constraint_parent := (combined C S).constraint_parent

private def joinValues (domains : Domains Y D) (a b : FreeValues domains boundary) :
    FreeValues domains (newParent boundary)
  | .inl i => a i
  | .inr i => b i

private theorem joinValues_val (domains : Domains Y D) (a b : FreeValues domains boundary)
    (x : I ⊕ I) : (joinValues domains a b x).val =
      Sum.elim (fun i => (a i).val) (fun i => (b i).val) x := by
  cases x <;> rfl

private theorem pullValues_join (domains : Domains Y D) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] (a b : FreeValues domains boundary) (r : Fin 3) :
    BoundarySubstitution.pullValues domains (pattern S r) (newParent boundary) (pattern_parent S r)
      (joinValues domains a b) =
      if r = 0 then splice S a b else if r = 1 then splice S b a else b := by
  funext i
  apply Subtype.ext
  change (joinValues domains a b (pattern S r i)).val =
    ((if r = 0 then splice S a b else if r = 1 then splice S b a else b) i).val
  rw [joinValues_val]
  fin_cases r <;> by_cases hi : i ∈ S <;> simp [pattern, splice, hi]

private theorem combined_relation [Finite I] (C : Presentation P₀ boundary)
    (hfree : Function.Injective C.free) (domains : Domains Y D) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] (a b : FreeValues domains boundary) :
    joinValues domains a b ∈ (combined C S).relation domains ↔
      splice S a b ∈ C.relation domains ∧ splice S b a ∈ C.relation domains ∧ b ∈ C.relation domains := by
  rw [show (combined C S).relation domains =
    {v | ∀ r : Fin 3, v ∈ (copy C S r).relation domains} from
      FiniteFamily.presentation_relation_of_free_injective (copy C S)
        (fun _ => Sum.inl_injective) domains]
  change (∀ r : Fin 3, joinValues domains a b ∈ (copy C S r).relation domains) ↔ _
  have hcopy (r : Fin 3) : joinValues domains a b ∈ (copy C S r).relation domains ↔
      (if r = 0 then splice S a b else if r = 1 then splice S b a else b) ∈ C.relation domains := by
    rw [copy, BoundarySubstitution.presentation_relation C hfree, Set.mem_setOf_eq, pullValues_join]
  constructor
  · intro h
    exact ⟨(hcopy 0).mp (h 0), (hcopy 1).mp (h 1), (hcopy 2).mp (h 2)⟩
  · rintro ⟨hab, hba, hb⟩ r
    apply (hcopy r).mpr
    fin_cases r
    · exact hab
    · exact hba
    · exact hb

/-- Exact semantic equality for the concrete three-copy constraint list. -/
theorem presentation_relation [Finite I] (C : Presentation P₀ boundary)
    (hfree : Function.Injective C.free) (domains : Domains Y D) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] :
    (presentation C S).relation domains = parallelogramExtension (C.relation domains) S := by
  classical
  ext a
  constructor
  · rintro ⟨ψ, hψ, hdom, hboundary⟩
    let b : FreeValues domains boundary := fun i =>
      ⟨ψ ((combined C S).free (.inr i)), hdom ((combined C S).free (.inr i))⟩
    have hcombined : joinValues domains a b ∈ (combined C S).relation domains := by
      refine ⟨ψ, hψ, hdom, ?_⟩
      intro x
      cases x with
      | inl i => exact hboundary i
      | inr i => rfl
    exact ⟨b, (combined_relation C hfree domains S a b).mp hcombined⟩
  · rintro ⟨b, hab, hba, hb⟩
    obtain ⟨ψ, hψ, hdom, hboundary⟩ :=
      (combined_relation C hfree domains S a b).mpr ⟨hab, hba, hb⟩
    exact ⟨ψ, hψ, hdom, fun i => hboundary (.inl i)⟩

theorem presentation_strict_of_failure [Finite I] (C : Presentation P₀ boundary)
    (hfree : Function.Injective C.free) (domains : Domains Y D) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] (hnot : ¬ParallelogramAt (C.relation domains) S) :
    C.relation domains ⊂ (presentation C S).relation domains := by
  rw [presentation_relation C hfree]
  exact parallelogramExtension_strict_of_failure hnot

theorem constraints_length [Finite I] (C : Presentation P₀ boundary) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] :
    (presentation C S).problem.constraints.length = 3 * C.problem.constraints.length := by
  change (FiniteFamily.problem (copy C S)).constraints.length = _
  rw [FiniteFamily.problem_constraints_length]
  simp only [copy, BoundarySubstitution.constraints_length, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

end ImpDichotomy.CSP.OrbitCover.ParallelogramCopies
