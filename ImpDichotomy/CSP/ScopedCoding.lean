import ImpDichotomy.CSP.ScopedPaths
import ImpDichotomy.Algorithm.FiniteScopeIndices
import ImpDichotomy.Algebra.MaximalCongruences

/-!
# Computable coding of projected scoped instances as actual CSP instances

Each listed constraint is a symbol of a finite language. Its finite distinct
scope is numbered by the computed sorted scope equivalence. Tables are mapped
along this equivalence, without classical language/coordinate choices. The
resulting actual instance has exactly the current variable subtype as its
variable type, so heterogeneous domains and unused ambient variables are exact.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algorithm Algebra

variable {n : ℕ} {D : Type} [DecidableEq D]

def codedLanguage (P : ScopedInstance (Fin n) D) : Language D where
  relationCount := P.constraints.length
  arity i := (P.constraints.get i).scope.card
  table i := (P.constraints.get i).table.image (fun a j =>
    a ((finiteScopeIndex (P.constraints.get i).scope).symm j))

theorem mem_codedLanguage_table (P : ScopedInstance (Fin n) D) (i : Fin P.constraints.length)
    (a : Fin ((P.constraints.get i).scope.card) → D) :
    a ∈ P.codedLanguage.table i ↔
      (fun x => a (finiteScopeIndex (P.constraints.get i).scope x)) ∈ (P.constraints.get i).table := by
  constructor
  · rintro h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
    simpa using hu
  · intro h
    exact Finset.mem_image.mpr ⟨_, h, by funext j; simp⟩

def codedConstraint (P : ScopedInstance (Fin n) D) (i : Fin P.constraints.length) :
    Constraint P.codedLanguage P.vars where
  symbol := i
  scope j := ⟨((finiteScopeIndex (P.constraints.get i).scope).symm j).val,
    P.scopes_subset _ (List.get_mem _ i) ((finiteScopeIndex (P.constraints.get i).scope).symm j).property⟩

def codedInstance (P : ScopedInstance (Fin n) D) : Instance P.codedLanguage P.vars :=
  ⟨List.ofFn P.codedConstraint⟩

def codedDomains (P : ScopedInstance (Fin n) D) : Domains P.vars D := fun x => P.domains x.val

theorem codedInstance_solution_iff (P : ScopedInstance (Fin n) D) (φ : P.vars → D) :
    φ ∈ P.codedInstance.Solutions ∧ Respects P.codedDomains φ ↔ φ ∈ P.Solutions := by
  constructor
  · rintro ⟨hsol, hdom⟩
    refine ⟨hdom, ?_⟩
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    have h := hsol (P.codedConstraint i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    change (φ ∘ (P.codedConstraint i).scope) ∈ P.codedLanguage.table i at h
    rw [mem_codedLanguage_table] at h
    simpa [codedConstraint, Satisfies] using h
  · rintro ⟨hdom, hsol⟩
    refine ⟨?_, hdom⟩
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    change (φ ∘ (P.codedConstraint i).scope) ∈ P.codedLanguage.table i
    rw [mem_codedLanguage_table]
    simpa [codedConstraint, Satisfies] using hsol (P.constraints.get i) (List.get_mem _ i)

theorem codedLanguage_preserves {k : ℕ} {w : (Fin k → D) → D}
    (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ c ∈ P.constraints, ∀ a : Fin k → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table) :
    Preserves P.codedLanguage w := by
  intro r a ha
  apply (P.mem_codedLanguage_table r _).mpr
  apply hclosed (P.constraints.get r) (List.get_mem _ r)
  intro i
  exact (P.mem_codedLanguage_table r (a i)).mp (ha i)

theorem valueStep_endpoints (P : ScopedInstance (Fin n) D) {u v : Fin n × D}
    (h : P.ValueStep u v) : u.1 ∈ P.vars ∧ v.1 ∈ P.vars := by
  obtain ⟨c, hc, x, y, hx, hy, hab⟩ := h
  exact ⟨hx ▸ P.scopes_subset c hc x.property, hy ▸ P.scopes_subset c hc y.property⟩

theorem coded_valueStep_iff (P : ScopedInstance (Fin n) D) (x y : P.vars) (a b : D) :
    P.ValueStep (x.val, a) (y.val, b) ↔
      ∃ link : ConstraintLink P.codedInstance x y, link.Supports P.codedDomains a b := by
  constructor
  · rintro ⟨c, hc, u, v, hux, hvy, huv⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    let j := finiteScopeIndex (P.constraints.get i).scope u
    let k := finiteScopeIndex (P.constraints.get i).scope v
    have hj : (P.codedConstraint i).scope j = x := by
      apply Subtype.ext
      simpa [codedConstraint, j] using hux
    have hk : (P.codedConstraint i).scope k = y := by
      apply Subtype.ext
      simpa [codedConstraint, k] using hvy
    let link : ConstraintLink P.codedInstance x y :=
      ⟨P.codedConstraint i, List.mem_ofFn.mpr ⟨i, rfl⟩, j, k, hj, hk⟩
    obtain ⟨z, hz, hadm, hzu, hzv⟩ :=
      (ScopedConstraint.mem_binaryProjection _ P.domains u v a b).mp huv
    let tuple : Fin ((P.constraints.get i).scope.card) → D :=
      fun q => z ((finiteScopeIndex (P.constraints.get i).scope).symm q)
    refine ⟨link, tuple, Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_, ?_, ?_⟩
    · constructor
      · intro q
        exact hadm _
      · intro q r hqr
        have hval := congrArg (fun v : P.vars => v.val) hqr
        change ((finiteScopeIndex (P.constraints.get i).scope).symm q).val =
          ((finiteScopeIndex (P.constraints.get i).scope).symm r).val at hval
        have heq : (finiteScopeIndex (P.constraints.get i).scope).symm q =
            (finiteScopeIndex (P.constraints.get i).scope).symm r :=
          Subtype.ext hval
        exact congrArg z heq
    · simpa [link, tuple, j] using hzu
    · simpa [link, tuple, k] using hzv
  · rintro ⟨link, z, hz, hadm, hfirst, hlast⟩
    rcases link with ⟨constraint, member, first, last, first_scope, last_scope⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    let c := P.constraints.get i
    let u : c.scope → D := fun q => z (finiteScopeIndex c.scope q)
    have hu : u ∈ c.table := (P.mem_codedLanguage_table i z).mp hz
    let uvar := (finiteScopeIndex c.scope).symm first
    let vvar := (finiteScopeIndex c.scope).symm last
    have hx : uvar.val = x.val := by
      have h := congrArg (fun q : P.vars => q.val) first_scope
      exact h
    have hy : vvar.val = y.val := by
      have h := congrArg (fun q : P.vars => q.val) last_scope
      exact h
    refine ⟨c, List.get_mem _ i, uvar, vvar, hx, hy, ?_⟩
    apply (c.mem_binaryProjection P.domains uvar vvar a b).mpr
    refine ⟨u, hu, ?_, ?_, ?_⟩
    · intro q
      have h := hadm.1 (finiteScopeIndex c.scope q)
      simpa [u, c, codedDomains, codedConstraint] using h
    · simpa [u, uvar] using hfirst
    · simpa [u, vvar] using hlast

end ImpDichotomy.CSP.ScopedInstance
