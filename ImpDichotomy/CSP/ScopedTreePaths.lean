import ImpDichotomy.CSP.ScopedConstraintLinks
import ImpDichotomy.CSP.ScopedCyclePaths

/-!
# Actual scoped paths for tree assignments

These paths retain the original scoped constraint and its two actual
argument positions. Their endpoint relation is transported exactly to the
existing finite-language coded path relation, so the existing cycle
consistency predicate supplies reflexivity without a new assumption.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {X D : Type} {P : ScopedInstance X D}

inductive TreePath (P : ScopedInstance X D) : X → X → Type
  | nil (x : X) : TreePath P x x
  | cons (c : ScopedConstraint X D) (hc : c ∈ P.constraints)
      (first last : c.scope) {z : X} (rest : TreePath P last.val z) :
      TreePath P first.val z

variable [DecidableEq D]

namespace TreePath

def Supports : {x y : X} → TreePath P x y → D → D → Prop
  | _, _, .nil x, a, b => a = b ∧ a ∈ P.domains x
  | _, _, .cons c _ first last rest, a, b =>
      ∃ d, (a, d) ∈ c.binaryProjection P.domains first last ∧ rest.Supports d b

def append : {x y z : X} → TreePath P x y → TreePath P y z → TreePath P x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons c hc first last rest, q => .cons c hc first last (rest.append q)

theorem Supports.append {x y z : X} {p : TreePath P x y} {q : TreePath P y z}
    {a b d : D} (hp : p.Supports a b) (hq : q.Supports b d) :
    (p.append q).Supports a d := by
  induction p generalizing a with
  | nil x => exact hp.1 ▸ hq
  | cons c hc first last rest ih =>
      obtain ⟨e, hae, heb⟩ := hp
      exact ⟨e, hae, ih heb hq⟩

theorem Supports.endpoints {x y : X} {p : TreePath P x y} {a b : D}
    (hp : p.Supports a b) : a ∈ P.domains x ∧ b ∈ P.domains y := by
  induction p generalizing a with
  | nil x => exact ⟨hp.2, hp.1 ▸ hp.2⟩
  | cons c hc first last rest ih =>
      obtain ⟨d, had, hdb⟩ := hp
      obtain ⟨row, _, hdom, hfirst, _⟩ :=
        (ScopedConstraint.mem_binaryProjection _ _ _ _ _ _).mp had
      exact ⟨hfirst ▸ hdom first, (ih hdb).2⟩

theorem supports_append_iff {x y z : X} (p : TreePath P x y) (q : TreePath P y z)
    (a b : D) : (p.append q).Supports a b ↔ ∃ d, p.Supports a d ∧ q.Supports d b := by
  constructor
  · intro h
    induction p generalizing a with
    | nil x => exact ⟨a, ⟨rfl, h.endpoints.1⟩, h⟩
    | cons c hc first last rest ih =>
        obtain ⟨e, hae, heb⟩ := h
        obtain ⟨d, hed, hdb⟩ := ih q e heb
        exact ⟨d, ⟨e, hae, hed⟩, hdb⟩
  · rintro ⟨d, had, hdb⟩
    exact had.append hdb

def reverse : {x y : X} → TreePath P x y → TreePath P y x
  | _, _, .nil x => .nil x
  | _, _, .cons c hc first last rest =>
      rest.reverse.append (.cons c hc last first (.nil first.val))

theorem Supports.reverse {x y : X} {p : TreePath P x y} {a b : D}
    (hp : p.Supports a b) : p.reverse.Supports b a := by
  induction p generalizing a with
  | nil x => exact ⟨hp.1.symm, hp.1 ▸ hp.2⟩
  | cons c hc first last rest ih =>
      obtain ⟨d, had, hdb⟩ := hp
      apply (ih hdb).append
      obtain ⟨row, hrow, hdom, hfirst, hlast⟩ :=
        (ScopedConstraint.mem_binaryProjection _ _ _ _ _ _).mp had
      refine ⟨a, ?_, rfl, hfirst ▸ hdom first⟩
      exact (ScopedConstraint.mem_binaryProjection _ _ _ _ _ _).mpr
        ⟨row, hrow, hdom, hlast, hfirst⟩

theorem supports_reverse_iff {x y : X} (p : TreePath P x y) (a b : D) :
    p.reverse.Supports b a ↔ p.Supports a b := by
  induction p generalizing a with
  | nil x => exact ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, Supports.reverse⟩
  | cons c hc first last rest ih =>
      constructor
      · intro h
        obtain ⟨d, hbd, hda⟩ := (supports_append_iff rest.reverse _ b a).mp h
        obtain ⟨e, hde, hea⟩ := hda
        have hea' : e = a := hea.1
        subst e
        have had : (a, d) ∈ c.binaryProjection P.domains first last := by
          obtain ⟨row, hrow, hdom, hlast, hfirst⟩ :=
            (ScopedConstraint.mem_binaryProjection _ _ _ _ _ _).mp hde
          exact (ScopedConstraint.mem_binaryProjection _ _ _ _ _ _).mpr
            ⟨row, hrow, hdom, hfirst, hlast⟩
        exact ⟨d, had, (ih d).mp hbd⟩
      · exact Supports.reverse

end TreePath

variable {n : ℕ}

theorem TreePath.exists_coded {P : ScopedInstance (Fin n) D} {x y : Fin n}
    (p : TreePath P x y) (hx : x ∈ P.vars) (hy : y ∈ P.vars) :
    ∃ q : ConstraintPath P.codedInstance ⟨x, hx⟩ ⟨y, hy⟩,
      ∀ a b, q.Supports P.codedDomains a b ↔ p.Supports a b := by
  induction p with
  | nil x => exact ⟨.nil _, fun _ _ => Iff.rfl⟩
  | cons c hc first last rest ih =>
      obtain ⟨link, hlink⟩ := P.exists_codedScopeLink c hc first last
      obtain ⟨path, hpath⟩ := ih (P.scopes_subset c hc last.property) hy
      refine ⟨.cons link path, ?_⟩
      intro a b
      constructor
      · rintro ⟨d, had, hdb⟩
        exact ⟨d, (hlink a d).mp had, (hpath d b).mp hdb⟩
      · rintro ⟨d, had, hdb⟩
        exact ⟨d, (hlink a d).mpr had, (hpath d b).mpr hdb⟩

theorem IsCycleConsistent.treePath_reflexive {P : ScopedInstance (Fin n) D}
    (hcycle : P.IsCycleConsistent) {x : Fin n} (hx : x ∈ P.vars)
    (p : TreePath P x x) (a : D) (ha : a ∈ P.domains x) : p.Supports a a := by
  obtain ⟨q, hq⟩ := p.exists_coded hx hx
  exact (hq a a).mp (hcycle.2 ⟨x, hx⟩ a ha q)

end ImpDichotomy.CSP.ScopedInstance
