import ImpDichotomy.Complexity.TypedScopedPalette

/-! # Exact solution and per-table operation transport into the fixed palette

Compatibility is required only for listed source constraints. The palette
itself contains every table of bounded arity, including incompatible tables;
no preservation theorem for that entire artificial language is assumed.
-/

namespace ImpDichotomy.Complexity.ScopedPaletteMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

noncomputable def positionEquiv (c : CSP.ScopedConstraint (Fin n) D) (hcard : c.scope.card≤R) :
    Fin ((RelationPaletteMachine.language D R).arity (symbol c hcard)) ≃ c.scope :=
  (finCongr (symbol_arity c hcard)).trans (finiteScopeIndex c.scope).symm

theorem palette_table_as_image (i : Fin (RelationPaletteMachine.language D R).relationCount)
    (p : RelationPaletteMachine.Palette D R) (h : RelationPaletteMachine.enumeration.symm i=p) :
    (RelationPaletteMachine.language D R).table i=p.2.image
      (fun a (j : Fin ((RelationPaletteMachine.language D R).arity i)) => a (j.cast (congrArg (fun q => q.1.val) h))) := by
  subst p
  simp only [RelationPaletteMachine.language,Fin.cast_refl,id_eq,Finset.image_id']

theorem symbol_table (c : CSP.ScopedConstraint (Fin n) D) (hcard : c.scope.card≤R) :
    (RelationPaletteMachine.language D R).table (symbol c hcard)=
      c.table.image (fun a j => a (positionEquiv c hcard j)) := by
  rw [palette_table_as_image (symbol c hcard) (RelationPaletteMachine.template c hcard) (Equiv.symm_apply_apply _ _)]
  simp only [RelationPaletteMachine.template,Finset.image_image,Function.comp_def]
  rfl

theorem mem_symbol_table (c : CSP.ScopedConstraint (Fin n) D) (hcard : c.scope.card≤R)
    (a : Fin ((RelationPaletteMachine.language D R).arity (symbol c hcard)) → D) :
    a∈(RelationPaletteMachine.language D R).table (symbol c hcard) ↔
      (fun x => a ((positionEquiv c hcard).symm x))∈c.table := by
  rw [symbol_table]
  constructor
  · rintro h
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp h
    simpa only [Equiv.apply_symm_apply] using hu
  · intro h
    exact Finset.mem_image.mpr ⟨_,h,by funext j; simp⟩

theorem numberedConstraint_satisfies (P : CSP.ScopedInstance (Fin n) D) (c : CSP.ScopedConstraint (Fin n) D)
    (hc : c∈P.constraints) (hcard : c.scope.card≤R) (φ : Fin P.vars.card → D) :
    (φ ∘ (numberedConstraint P c hc hcard).scope)∈
        (RelationPaletteMachine.language D R).table (numberedConstraint P c hc hcard).symbol ↔
      (fun x : c.scope => φ (finiteScopeIndex P.vars ⟨x.val,P.scopes_subset c hc x.property⟩))∈c.table := by
  change (φ ∘ (numberedConstraint P c hc hcard).scope)∈
    (RelationPaletteMachine.language D R).table (symbol c hcard) ↔ _
  rw [mem_symbol_table]
  have heq : (fun x : c.scope => (φ ∘ (numberedConstraint P c hc hcard).scope) ((positionEquiv c hcard).symm x))=
      (fun x : c.scope => φ (finiteScopeIndex P.vars ⟨x.val,P.scopes_subset c hc x.property⟩)) := by
    funext x
    change φ (finiteScopeIndex P.vars ⟨(positionEquiv c hcard ((positionEquiv c hcard).symm x)).val,_⟩)=_
    simp only [Equiv.apply_symm_apply]
  rw [heq]

theorem numberedInstance_solution_iff (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (φ : Fin P.vars.card → D) :
    φ∈(numberedInstance P hcard).Solutions ∧ CSP.Respects (numberedDomains P) φ ↔
      (fun x => φ (finiteScopeIndex P.vars x))∈P.Solutions := by
  constructor
  · rintro ⟨hsol,hdom⟩
    refine ⟨?_,?_⟩
    · intro x
      simpa only [numberedDomains,Equiv.symm_apply_apply] using hdom (finiteScopeIndex P.vars x)
    · intro c hc
      have h := hsol (numberedConstraint P c hc (hcard c hc))
        (List.mem_map.mpr ⟨⟨c,hc⟩,List.mem_attach _ _,rfl⟩)
      exact (numberedConstraint_satisfies P c hc (hcard c hc) φ).mp h
  · rintro ⟨hdom,hsol⟩
    refine ⟨?_,?_⟩
    · intro c hc
      obtain ⟨source,_,rfl⟩:=List.mem_map.mp hc
      exact (numberedConstraint_satisfies P source.val source.property (hcard _ source.property) φ).mpr
        (hsol source.val source.property)
    · intro i
      simpa only [Equiv.apply_symm_apply] using hdom ((finiteScopeIndex P.vars).symm i)

theorem numberedInstance_satisfiable_iff (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R) :
    (∃φ,φ∈(numberedInstance P hcard).Solutions ∧ CSP.Respects (numberedDomains P) φ) ↔ P.Solutions.Nonempty := by
  constructor
  · rintro ⟨φ,hφ⟩
    exact ⟨_,(numberedInstance_solution_iff P hcard φ).mp hφ⟩
  · rintro ⟨φ,hφ⟩
    refine ⟨fun i => φ ((finiteScopeIndex P.vars).symm i),?_⟩
    apply (numberedInstance_solution_iff P hcard _).mpr
    simpa only [Equiv.symm_apply_apply] using hφ

theorem numberedConstraint_preserves {m : ℕ} (w : (Fin m → D) → D)
    (P : CSP.ScopedInstance (Fin n) D) (c : CSP.ScopedConstraint (Fin n) D) (hc : c∈P.constraints)
    (hcard : c.scope.card≤R)
    (hclosed : ∀a : Fin m → c.scope → D,(∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (a : Fin m → Fin ((RelationPaletteMachine.language D R).arity (numberedConstraint P c hc hcard).symbol) → D)
    (ha : ∀i,a i∈(RelationPaletteMachine.language D R).table (numberedConstraint P c hc hcard).symbol) :
    (fun x => w (fun i => a i x))∈(RelationPaletteMachine.language D R).table (numberedConstraint P c hc hcard).symbol := by
  apply (mem_symbol_table c hcard _).mpr
  exact hclosed _ (fun i => (mem_symbol_table c hcard _).mp (ha i))

end ImpDichotomy.Complexity.ScopedPaletteMachine
