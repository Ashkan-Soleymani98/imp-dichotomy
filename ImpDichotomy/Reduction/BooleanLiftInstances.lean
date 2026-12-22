import ImpDichotomy.Reduction.BooleanLiftedLanguage

/-!
# Boolean CSP instances and their actual column-block interpretations

Every variable, including an unused declaration, receives its universe
constraint. A target solution therefore gives an actual binary clone
operation at every original variable. Shared columns and injectivity of
the operation's truth table make all occurrences decode consistently.
-/

namespace ImpDichotomy.Reduction.BooleanInterpretation

open Algebra

variable {D X : Type} [Fintype D] [Fintype X] {C : OperationClone D} {K : ℕ}

noncomputable def liftInstance (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (P : Instance Δ X) : Instance (language W Δ) (X × Column D) := by
  classical
  exact ⟨P.constraints.map (originalConstraint W Δ) ++
    (Finset.univ : Finset X).toList.map (domainConstraint W Δ)⟩

theorem original_mem (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (P : Instance Δ X) (c : Constraint Δ X) (hc : c ∈ P.constraints) :
    originalConstraint W Δ c ∈ (liftInstance W Δ P).constraints := by
  classical
  exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

theorem domain_mem (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (P : Instance Δ X) (x : X) : domainConstraint W Δ x ∈ (liftInstance W Δ P).constraints := by
  classical
  exact List.mem_append_right _ (List.mem_map.mpr ⟨x, by simp, rfl⟩)

theorem source_solution (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (P : Instance Δ X) (assignment : X × Column D → D)
    (h : assignment ∈ (liftInstance W Δ P).Solutions) :
    ∃ source : X → Fin 2, source ∈ P.Solutions := by
  classical
  have hchoices (x : X) : ∃ f : C.BinaryOperation, ∀ col, f.val col = assignment (x, col) :=
    (domain_satisfied_iff W Δ x assignment).mp (h _ (domain_mem W Δ P x))
  choose blocks hblocks using hchoices
  refine ⟨fun x => W.color (blocks x), ?_⟩
  intro c hc
  obtain ⟨rows, hrows, hvalues⟩ :=
    (original_satisfied_iff W Δ c assignment).mp (h _ (original_mem W Δ P c hc))
  have heq : rows = fun j => blocks (c.scope j) := by
    funext j
    apply Subtype.ext
    funext col
    exact (hvalues j col).trans (hblocks (c.scope j) col).symm
  rw [heq] at hrows
  exact hrows

theorem exists_lifted_solution (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2))
    (P : Instance Δ X) (source : X → Fin 2) (hsource : source ∈ P.Solutions) :
    (liftInstance W Δ P).Solutions.Nonempty := by
  classical
  choose lift hlift using W.color_surjective
  let assignment : X × Column D → D := fun p => (lift (source p.1)).val p.2
  refine ⟨assignment, ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hc
    apply (original_satisfied_iff W Δ original assignment).mpr
    refine ⟨fun j => lift (source (original.scope j)), ?_, fun _ _ => rfl⟩
    simpa only [hlift] using hsource original ho
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact (domain_satisfied_iff W Δ x assignment).mpr ⟨lift (source x), fun _ => rfl⟩

theorem satisfiable_iff (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2)) (P : Instance Δ X) :
    (liftInstance W Δ P).Solutions.Nonempty ↔ P.Solutions.Nonempty := by
  constructor
  · rintro ⟨assignment, h⟩
    exact source_solution W Δ P assignment h
  · rintro ⟨source, hsource⟩
    exact exists_lifted_solution W Δ P source hsource

theorem variable_count : Fintype.card (X × Column D) = Fintype.card X * Fintype.card D ^ 2 := by
  simp [Column]

theorem constraint_count (W : BoundedBooleanCoding C K) (Δ : Language (Fin 2)) (P : Instance Δ X) :
    (liftInstance W Δ P).constraints.length = P.constraints.length + Fintype.card X := by
  classical
  simp [liftInstance]

end ImpDichotomy.Reduction.BooleanInterpretation
