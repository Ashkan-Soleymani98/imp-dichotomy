import ImpDichotomy.Complexity.ScopedPaletteCorrectness
import ImpDichotomy.CSP.BoundedScopedArity

/-! # A fixed-language ordinary CSP instance for each bounded scoped instance -/

namespace ImpDichotomy.Complexity.ScopedPaletteMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

noncomputable def symbol (c : CSP.ScopedConstraint (Fin n) D) (hcard : c.scope.card≤R) :
    Fin (RelationPaletteMachine.language D R).relationCount :=
  RelationPaletteMachine.enumeration (RelationPaletteMachine.template c hcard)

theorem symbol_arity (c : CSP.ScopedConstraint (Fin n) D) (hcard : c.scope.card≤R) :
    (RelationPaletteMachine.language D R).arity (symbol c hcard)=c.scope.card := by
  simp only [RelationPaletteMachine.language,symbol,Equiv.symm_apply_apply,RelationPaletteMachine.template]

noncomputable def numberedConstraint (P : CSP.ScopedInstance (Fin n) D) (c : CSP.ScopedConstraint (Fin n) D)
    (hc : c∈P.constraints) (hcard : c.scope.card≤R) : Constraint (RelationPaletteMachine.language D R) (Fin P.vars.card) where
  symbol := symbol c hcard
  scope j := finiteScopeIndex P.vars
    ⟨((finiteScopeIndex c.scope).symm (j.cast (symbol_arity c hcard))).val,
      P.scopes_subset c hc ((finiteScopeIndex c.scope).symm (j.cast (symbol_arity c hcard))).property⟩

noncomputable def numberedInstance (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R) :
    Instance (RelationPaletteMachine.language D R) (Fin P.vars.card) :=
  ⟨P.constraints.attach.map (fun c => numberedConstraint P c.val c.property (hcard c.val c.property))⟩

theorem erase_numberedConstraint (P : CSP.ScopedInstance (Fin n) D) (c : CSP.ScopedConstraint (Fin n) D)
    (hc : c∈P.constraints) (hcard : c.scope.card≤R) :
    BinaryInput.Unbounded.eraseConstraint (numberedConstraint P c hc hcard)=
      constraint (R := R) (ScopedTableMachine.eraseConstraint c,ScopedTableMachine.scopeData P.vars) := by
  rw [constraint_eq_of_represents P c hc hcard _ (ScopedTableMachine.eraseConstraint_represents c)]
  apply Prod.ext
  · rfl
  · change List.ofFn (fun j => ((numberedConstraint P c hc hcard).scope j).val)=
      renumber (ScopedTableMachine.scopeData c.scope,ScopedTableMachine.scopeData P.vars)
    apply List.ext_getElem (by simp [renumber,ScopedTableMachine.scopeData,finiteScopeEnumeration_length,numberedConstraint,symbol_arity])
    intro i hi hj
    have hiscope : i<(finiteScopeEnumeration c.scope).length := by simpa [renumber,ScopedTableMachine.scopeData] using hj
    simp only [renumber,List.getElem_ofFn,ScopedTableMachine.scopeData,List.getElem_map]
    change _=index (((finiteScopeEnumeration c.scope)[i]'hiscope).val.val,ScopedTableMachine.scopeData P.vars)
    rw [scopeData_index P.vars ⟨((finiteScopeEnumeration c.scope)[i]'hiscope).val,
      P.scopes_subset c hc ((finiteScopeEnumeration c.scope)[i]'hiscope).property⟩]
    rfl

theorem ordinary_numberedInstance (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    ordinary (R := R) raw=
      ((numberedInstance P hcard).constraints.map BinaryInput.Unbounded.eraseConstraint,List.ofFn (numberedDomains P)) := by
  apply Prod.ext
  · rw [ordinary_eq_canonical P raw hraw hcard]
    change (P.constraints.map ScopedTableMachine.eraseConstraint).map
      (fun c => constraint (R := R) (c,activeIndices (ScopedInstanceMachine.canonical P)))=_
    rw [activeIndices_represents P _ (ScopedInstanceMachine.canonical_represents P)]
    unfold numberedInstance
    simp only [List.map_map,Function.comp_def,erase_numberedConstraint]
    exact (List.attach_map_val (f := fun c => constraint (R := R)
      (ScopedTableMachine.eraseConstraint c,ScopedTableMachine.scopeData P.vars))).symm
  · exact ordinary_domains_represents P raw hraw

end ImpDichotomy.Complexity.ScopedPaletteMachine
