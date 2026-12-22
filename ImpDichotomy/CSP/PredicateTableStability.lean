import ImpDichotomy.CSP.NativeCoordinateStability

/-!
# Recovering literal table stability from physical predicate stability

An actual assignment supplies values at unused names.  Scope injectivity
then extends every table row to a physical assignment, so stability of
the physical predicate implies stability of each actual table occurrence.
The seed requirement is explicit and is discharged by actual solution
witnesses in copied-cover applications; no carrier nonemptiness is hidden.
-/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Relations

variable {X : Type} {A : X → Type} [DecidableEq X]

noncomputable def realizeRow (c : Constraint X A) (seed : ∀ x, A x)
    (row : ∀ i, A (c.scope i)) : ∀ x, A x := by
  classical
  exact fun x => if hx : ∃ i, c.scope i = x then
    castValue (Classical.choose_spec hx) (row (Classical.choose hx)) else seed x

theorem realizeRow_scope (c : Constraint X A) (hinj : Function.Injective c.scope)
    (seed : ∀ x, A x) (row : ∀ i, A (c.scope i)) (i : c.Index) :
    c.realizeRow seed row (c.scope i) = row i := by
  classical
  have hx : ∃ j, c.scope j = c.scope i := ⟨i,rfl⟩
  have hji : Classical.choose hx = i := hinj (Classical.choose_spec hx)
  simp only [realizeRow,dif_pos hx]
  change castValue (A := A) (congrArg c.scope hji) (row (Classical.choose hx)) = row i
  rw [castValue_comp c.scope hji]
  exact castValue_assignment hji row

theorem table_stableAt_of_predicate (c : Constraint X A) [DecidableEq c.Index]
    (hinj : Function.Injective c.scope) (seed : ∀ x, A x)
    (x : X) (σ : Set (A x × A x)) (hc : StableAt c.predicate x σ)
    (i : c.Index) (e : c.scope i = x) :
    StableAt c.relation i {p | (castValue e p.1,castValue e p.2) ∈ σ} := by
  subst x
  intro row hrow b hpair
  let a := c.realizeRow seed row
  have heq : (fun j => a (c.scope j)) = row :=
    funext (fun j => c.realizeRow_scope hinj seed row j)
  have ha : a ∈ c.predicate := by
    change (fun j => a (c.scope j)) ∈ c.relation
    rwa [heq]
  have hp : (a (c.scope i),b) ∈ σ := by
    simpa only [a,c.realizeRow_scope hinj seed row i] using hpair
  have hnew := hc a ha b hp
  change (fun j => Function.update a (c.scope i) b (c.scope j)) ∈ c.relation at hnew
  rw [c.tuple_update_scope hinj,heq] at hnew
  exact hnew

end ImpDichotomy.CSP.Heterogeneous.Constraint
