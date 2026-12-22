import ImpDichotomy.CSP.CycleConsistency

/-! # Pulling cycle consistency back through actual constraint-coordinate maps

Every listed source constraint must have a listed target occurrence with a
coordinate bijection, the exact scope diagram and the exact finite table.
The proof lifts individual links and paths; it does not replace prescribed
paths by an existential connectivity relation. Nullary constraints remain
listed even though they contribute no link positions.
-/

namespace ImpDichotomy.CSP

variable {X Y D : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D]
  {Γ Δ : Language D}

structure ConstraintCoordinateTransport (e : X ≃ Y) (c : Constraint Γ X) (q : Constraint Δ Y) where
  positions : Fin (Γ.arity c.symbol) ≃ Fin (Δ.arity q.symbol)
  scope_eq : ∀i,q.scope (positions i)=e (c.scope i)
  table_iff : ∀a,(fun j => a (positions.symm j))∈Δ.table q.symbol ↔ a∈Γ.table c.symbol

namespace ConstraintCoordinateTransport

variable {e : X ≃ Y} {c : Constraint Γ X} {q : Constraint Δ Y}

omit [DecidableEq X] [DecidableEq Y] [DecidableEq D] in
theorem target_scope (T : ConstraintCoordinateTransport e c q) (j : Fin (Δ.arity q.symbol)) :
    q.scope j=e (c.scope (T.positions.symm j)) := by
  simpa only [Equiv.apply_symm_apply] using T.scope_eq (T.positions.symm j)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq D] in
theorem pull_table (T : ConstraintCoordinateTransport e c q) (a : Fin (Δ.arity q.symbol) → D) :
    a∈Δ.table q.symbol ↔ (fun i => a (T.positions i))∈Γ.table c.symbol := by
  simpa only [Equiv.apply_symm_apply] using T.table_iff (fun i => a (T.positions i))

theorem admissible_iff (T : ConstraintCoordinateTransport e c q)
    (A : Domains X D) (B : Domains Y D) (hdomains : ∀x,B (e x)=A x)
    (a : Fin (Δ.arity q.symbol) → D) :
    TupleAdmissible q B a ↔ TupleAdmissible c A (fun i => a (T.positions i)) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      simpa only [T.scope_eq,hdomains] using h.1 (T.positions i)
    · intro i j hij
      exact h.2 _ _ ((T.scope_eq i).trans ((congrArg e hij).trans (T.scope_eq j).symm))
  · intro h
    refine ⟨?_,?_⟩
    · intro j
      simpa only [T.target_scope,hdomains,Equiv.apply_symm_apply] using h.1 (T.positions.symm j)
    · intro i j hij
      have he : c.scope (T.positions.symm i)=c.scope (T.positions.symm j) :=
        e.injective ((T.target_scope i).symm.trans (hij.trans (T.target_scope j)))
      simpa only [Equiv.apply_symm_apply] using h.2 _ _ he

def link {P : Instance Γ X} {Q : Instance Δ Y} {x y : X}
    (L : ConstraintLink P x y) (q : Constraint Δ Y) (hq : q∈Q.constraints)
    (T : ConstraintCoordinateTransport e L.constraint q) : ConstraintLink Q (e x) (e y) where
  constraint := q
  member := hq
  first := T.positions L.first
  last := T.positions L.last
  first_scope := (T.scope_eq L.first).trans (congrArg e L.first_scope)
  last_scope := (T.scope_eq L.last).trans (congrArg e L.last_scope)

theorem link_supports_iff {P : Instance Γ X} {Q : Instance Δ Y} {x y : X}
    (L : ConstraintLink P x y) (q : Constraint Δ Y) (hq : q∈Q.constraints)
    (T : ConstraintCoordinateTransport e L.constraint q)
    (A : Domains X D) (B : Domains Y D) (hdomains : ∀x,B (e x)=A x) (a b : D) :
    (link L q hq T).Supports B a b ↔ L.Supports A a b := by
  constructor
  · rintro ⟨u,hu,hadm,hfirst,hlast⟩
    exact ⟨_,(T.pull_table u).mp hu,(T.admissible_iff A B hdomains u).mp hadm,hfirst,hlast⟩
  · rintro ⟨u,hu,hadm,hfirst,hlast⟩
    refine ⟨fun j => u (T.positions.symm j),(T.table_iff u).mpr hu,?_,?_,?_⟩
    · apply (T.admissible_iff A B hdomains _).mpr
      simpa only [Equiv.symm_apply_apply] using hadm
    · simpa only [link,Equiv.symm_apply_apply] using hfirst
    · simpa only [link,Equiv.symm_apply_apply] using hlast

end ConstraintCoordinateTransport

theorem constraintPath_exists_coordinate_lift {P : Instance Γ X} {Q : Instance Δ Y} (e : X ≃ Y)
    (hmap : ∀c∈P.constraints,∃q∈Q.constraints,Nonempty (ConstraintCoordinateTransport e c q))
    (A : Domains X D) (B : Domains Y D) (hdomains : ∀x,B (e x)=A x)
    {x y : X} (path : ConstraintPath P x y) :
    ∃target : ConstraintPath Q (e x) (e y),∀a b,target.Supports B a b ↔ path.Supports A a b := by
  induction path with
  | nil x =>
    refine ⟨.nil _,?_⟩
    intro a b
    simp only [ConstraintPath.Supports,hdomains]
  | @cons x z y L rest ih =>
    obtain ⟨q,hq,⟨T⟩⟩:=hmap L.constraint L.member
    obtain ⟨target,htarget⟩:=ih
    refine ⟨.cons (T.link L q hq) target,?_⟩
    intro a b
    simp only [ConstraintPath.Supports,ConstraintCoordinateTransport.link_supports_iff,hdomains,htarget]

theorem oneConsistent_of_coordinate_lifts {P : Instance Γ X} {Q : Instance Δ Y} (e : X ≃ Y)
    (hmap : ∀c∈P.constraints,∃q∈Q.constraints,Nonempty (ConstraintCoordinateTransport e c q))
    (A : Domains X D) (B : Domains Y D) (hdomains : ∀x,B (e x)=A x)
    (hQ : IsOneConsistent Q B) : IsOneConsistent P A := by
  intro c hc i a ha
  obtain ⟨q,hq,⟨T⟩⟩:=hmap c hc
  have ha' : a∈B (q.scope (T.positions i)) := by simpa only [T.scope_eq,hdomains] using ha
  obtain ⟨u,hu,hadm,hvalue⟩:=hQ q hq (T.positions i) a ha'
  exact ⟨_,(T.pull_table u).mp hu,(T.admissible_iff A B hdomains u).mp hadm,hvalue⟩

theorem cycleConsistent_of_coordinate_lifts {P : Instance Γ X} {Q : Instance Δ Y} (e : X ≃ Y)
    (hmap : ∀c∈P.constraints,∃q∈Q.constraints,Nonempty (ConstraintCoordinateTransport e c q))
    (A : Domains X D) (B : Domains Y D) (hdomains : ∀x,B (e x)=A x)
    (hQ : IsCycleConsistent Q B) : IsCycleConsistent P A := by
  refine ⟨oneConsistent_of_coordinate_lifts e hmap A B hdomains hQ.1,?_⟩
  intro x a ha path
  obtain ⟨target,htarget⟩:=constraintPath_exists_coordinate_lift e hmap A B hdomains path
  exact (htarget a a).mp (hQ.2 (e x) a (by simpa only [hdomains] using ha) target)

end ImpDichotomy.CSP
