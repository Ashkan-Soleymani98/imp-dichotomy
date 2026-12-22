import ImpDichotomy.Complexity.ScopedOrderEmbeddings
import ImpDichotomy.Complexity.LocalWeakeningClassification

/-! # Literal embedding of local weakening tables into original variable names

Increasing positions preserve the canonical scope and tuple order. The
machine's position substitution therefore represents the actual embedded
constraint, including empty scopes and arbitrary original binary names.
-/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n k : ℕ}

noncomputable def embedRow (e : Fin k↪oFin n) (S : Finset (Fin k)) (row : S→D) :
    (S.map e.toEmbedding)→D := fun j => row ((mapScopeEquiv e S).symm j)

theorem embedRow_apply (e : Fin k↪oFin n) (S : Finset (Fin k)) (row : S→D) (i : S) :
    embedRow e S row (mapScopeEquiv e S i)=row i := by
  simp only [embedRow,Equiv.symm_apply_apply]

theorem embedRow_injective (e : Fin k↪oFin n) (S : Finset (Fin k)) :
    Function.Injective (embedRow (D := D) e S) := by
  intro a b h
  funext i
  simpa only [embedRow_apply] using congrFun h (mapScopeEquiv e S i)

noncomputable def embedConstraint (e : Fin k↪oFin n) (c : CSP.ScopedConstraint (Fin k) D) :
    CSP.ScopedConstraint (Fin n) D where
  scope := c.scope.map e.toEmbedding
  table := c.table.image (embedRow e c.scope)

theorem tupleData_embedRow (e : Fin k↪oFin n) (S : Finset (Fin k)) (row : S→D) :
    ScopedTableMachine.tupleData (S.map e.toEmbedding) (embedRow e S row)=
      ScopedTableMachine.tupleData S row := by
  rw [ScopedTableMachine.tupleData,←enumeration_map_orderEmbedding e S,List.map_map]
  apply List.map_congr_left
  intro i _
  exact embedRow_apply e S row i

theorem embedConstraint_represents (e : Fin k↪oFin n) (c : CSP.ScopedConstraint (Fin k) D)
    (raw : ScopedTableMachine.ConstraintData (D := D)) (hraw : ScopedTableMachine.Represents c raw) :
    ScopedTableMachine.Represents (embedConstraint e c) (raw.1.map (liftScopeName e),raw.2) := by
  refine ⟨?_,?_⟩
  · rw [hraw.1,scopeData_map_orderEmbedding]
    rfl
  · intro values
    rw [hraw.2]
    constructor
    · rintro ⟨row,hrow,heq⟩
      exact ⟨embedRow e c.scope row,Finset.mem_image.mpr ⟨row,hrow,rfl⟩,
        (tupleData_embedRow e c.scope row).trans heq⟩
    · rintro ⟨row,hrow,heq⟩
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hrow
      exact ⟨a,ha,(tupleData_embedRow e c.scope a).symm.trans heq⟩

theorem embedded_satisfaction_iff (e : Fin k↪oFin n) (c : CSP.ScopedConstraint (Fin k) D)
    (a : Fin n→D) :
    (fun j : (embedConstraint e c).scope => a j.val)∈(embedConstraint e c).table ↔
      (fun i : c.scope => a (e i.val))∈c.table := by
  constructor
  · intro h
    obtain ⟨row,hrow,heq⟩ := Finset.mem_image.mp h
    have hv : row=(fun i : c.scope => a (e i.val)) := by
      funext i
      have hi := congrFun heq (mapScopeEquiv e c.scope i)
      rw [embedRow_apply] at hi
      exact hi
    exact hv ▸ hrow
  · intro h
    refine Finset.mem_image.mpr ⟨_,h,?_⟩
    funext j
    change a (e ((mapScopeEquiv e c.scope).symm j).val)=a j.val
    exact congrArg a (congrArg Subtype.val ((mapScopeEquiv e c.scope).apply_symm_apply j))

theorem embedded_table_closed {r : ℕ} (w : (Fin r→D)→D)
    (e : Fin k↪oFin n) (c : CSP.ScopedConstraint (Fin k) D)
    (hc : Algebra.IsSubuniverse (Algebra.powerOperation w) (c.table : Set (c.scope→D))) :
    Algebra.IsSubuniverse (Algebra.powerOperation w)
      ((embedConstraint e c).table : Set ((embedConstraint e c).scope→D)) := by
  intro rows hrows
  choose a ha heq using fun j => Finset.mem_image.mp (hrows j)
  refine Finset.mem_image.mpr ⟨Algebra.powerOperation w a,hc a ha,?_⟩
  funext i
  change w (fun j => a j ((mapScopeEquiv e c.scope).symm i))=w (fun j => rows j i)
  apply congrArg w
  funext j
  exact congrFun (heq j) i

theorem position_scopeData (S : Finset (Fin n)) (i : ℕ) :
    position (i,ScopedTableMachine.scopeData S)=liftScopeName (scopeOrderEmbedding S) i := by
  rw [position,scopeData_eq_ofFn_embedding]
  simp only [List.getElem?_ofFn,liftScopeName]
  split_ifs <;> rfl

theorem instantiate_scope_represents (S : Finset (Fin n))
    (c : CSP.ScopedConstraint (Fin S.card) D) (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) :
    ScopedTableMachine.Represents (embedConstraint (scopeOrderEmbedding S) c)
      (instantiate (raw,ScopedTableMachine.scopeData S)) := by
  have hpositions : (fun i => position (i,ScopedTableMachine.scopeData S))=
      liftScopeName (scopeOrderEmbedding S) := funext (position_scopeData S)
  simpa only [instantiate,subscope,hpositions] using embedConstraint_represents (scopeOrderEmbedding S) c raw hraw

noncomputable def scopedRecipe {R : ℕ} (c : CSP.ScopedConstraint (Fin n) D)
    (_hc : c.scope.card≤R) (_domains : CSP.Domains (Fin n) D)
    (recipe : LocalWeakeningCatalogue.Recipe D c.scope.card) : CSP.ScopedConstraint (Fin n) D :=
  embedConstraint (scopeOrderEmbedding c.scope) ⟨recipe.1,recipe.2⟩

theorem instantiated_recipe_represents {R : ℕ} (c : CSP.ScopedConstraint (Fin n) D)
    (hc : c.scope.card≤R) (domains : CSP.Domains (Fin n) D)
    (recipe : LocalWeakeningCatalogue.Recipe D c.scope.card)
    (raw : ScopedTableMachine.ConstraintData (D := D)) (hraw : ScopedTableMachine.Represents c raw) :
    ScopedTableMachine.Represents (scopedRecipe c hc domains recipe)
      (instantiate (LocalWeakeningCatalogue.erase recipe,raw.1)) := by
  rw [hraw.1]
  exact instantiate_scope_represents c.scope ⟨recipe.1,recipe.2⟩ _
    (ScopedTableMachine.eraseConstraint_represents ⟨recipe.1,recipe.2⟩)

end ImpDichotomy.Complexity.LocalWeakeningMachine
