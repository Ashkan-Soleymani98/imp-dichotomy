import ImpDichotomy.CSP.ScopedFibers

/-!
# Rooted constraint trees for domain propagation

These are the actual tree witnesses in the proof of Zhuk, Lemma 9.1
(`https://arxiv.org/html/1704.01914`, Section 9.1). Each constructor takes
fresh copies of its children and identifies only their roots with the
distinct positions of one original constraint. In particular, two uses of
the same child syntax denote independent copies, not shared variables.

The interpretation below records a tuple at every constraint occurrence.
It therefore retains all existential witnesses, rather than treating a
tree-defined relation as an unspecified invariant relation.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra

variable {X D : Type}

/-- A rooted incidence tree whose constraint occurrences are labelled by
actual constraints of `P`. Every leaf is an unconstrained copy of its parent
variable. -/
inductive PropagationTree (P : ScopedInstance X D) : X → Type
  | leaf (x : X) : PropagationTree P x
  | node (c : ScopedConstraint X D) (hc : c ∈ P.constraints)
      (root : c.scope) (children : (j : c.scope) → PropagationTree P j.val) :
      PropagationTree P root.val

namespace PropagationTree

variable {P : ScopedInstance X D}

/-- Existential interpretation of a tree, with the given restrictions at
all variable occurrences. The root child enforces the root restriction. -/
def Accepts (domains : Domains X D) : {x : X} → PropagationTree P x → D → Prop
  | _, .leaf x, a => a ∈ domains x
  | _, .node c _ root children, a =>
      ∃ u ∈ c.table, u root = a ∧ ∀ j, Accepts domains (children j) (u j)

@[simp] theorem accepts_leaf (domains : Domains X D) (x : X) (a : D) :
    Accepts domains (.leaf (P := P) x) a ↔ a ∈ domains x := Iff.rfl

@[simp] theorem accepts_node (domains : Domains X D) (c : ScopedConstraint X D)
    (hc : c ∈ P.constraints) (root : c.scope)
    (children : (j : c.scope) → PropagationTree P j.val) (a : D) :
    Accepts domains (.node c hc root children) a ↔
      ∃ u ∈ c.table, u root = a ∧ ∀ j, Accepts domains (children j) (u j) := Iff.rfl

theorem accepts_mem {domains : Domains X D} {x : X} (T : PropagationTree P x)
    {a : D} (ha : T.Accepts domains a) : a ∈ domains x := by
  induction T generalizing a with
  | leaf x => exact ha
  | node c hc root children ih =>
      obtain ⟨u, _, hur, hu⟩ := ha
      simpa only [hur] using ih root (hu root)

theorem accepts_mono {A B : Domains X D} (hAB : ∀ x, A x ⊆ B x)
    {x : X} (T : PropagationTree P x) {a : D} (ha : T.Accepts A a) :
    T.Accepts B a := by
  induction T generalizing a with
  | leaf x => exact hAB x ha
  | node c hc root children ih =>
      obtain ⟨u, hu, hur, hchildren⟩ := ha
      exact ⟨u, hu, hur, fun j => ih j (hchildren j)⟩

/-- A supported current value extends through every finite constraint tree.
This is the maximality argument behind the propagation procedure. -/
theorem accepts_of_oneConsistent {A B : Domains X D}
    (hAB : ∀ x, A x ⊆ B x) (hA : (P.withDomains A).IsOneConsistent)
    {x : X} (T : PropagationTree P x) {a : D} (ha : a ∈ A x) :
    T.Accepts B a := by
  induction T generalizing a with
  | leaf x => exact hAB x ha
  | node c hc root children ih =>
      obtain ⟨u, hu, hadm, hur⟩ := hA c hc root a ha
      exact ⟨u, hu, hur, fun j => ih j (hadm j)⟩

/-- Actual solutions give an interpretation of every occurrence in a tree.
The membership hypothesis is needed only for the root; all other labels
belong to an original constraint scope. -/
theorem accepts_of_solution {A : Domains X D} {φ : P.vars → D}
    (hφ : φ ∈ (P.withDomains A).Solutions)
    {x : X} (T : PropagationTree P x) (hx : x ∈ P.vars) :
    T.Accepts A (φ ⟨x, hx⟩) := by
  induction T with
  | leaf x => exact hφ.1 _
  | node c hc root children ih =>
      refine ⟨fun j => φ ⟨j.val, P.scopes_subset c hc j.property⟩,
        hφ.2 c hc, ?_, ?_⟩
      · rfl
      · intro j
        exact ih j (P.scopes_subset c hc j.property)

/-- All tree-defined domains remain subuniverses of the given operation. -/
theorem accepts_closed {r : ℕ} {w : (Fin r → D) → D} {domains : Domains X D}
    (hdom : ∀ x, IsSubuniverse w (domains x : Set D))
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    {x : X} (T : PropagationTree P x) : IsSubuniverse w {a | T.Accepts domains a} := by
  classical
  induction T with
  | leaf x => exact hdom x
  | node c hc root children ih =>
      intro a ha
      choose u hu hur hchildren using ha
      refine ⟨fun j => w (fun i => u i j), hconstraints c hc u hu, ?_, ?_⟩
      · exact congrArg w (funext hur)
      · intro j
        exact ih j _ (fun i => hchildren i j)

variable [Fintype D]

/-- The finite domain defined by a concrete tree. -/
noncomputable def values (domains : Domains X D) {x : X} (T : PropagationTree P x) : Finset D := by
  classical
  exact Finset.univ.filter (T.Accepts domains)

@[simp] theorem mem_values (domains : Domains X D) {x : X}
    (T : PropagationTree P x) (a : D) : a ∈ T.values domains ↔ T.Accepts domains a := by
  classical
  simp [values]

theorem values_subset (domains : Domains X D) {x : X} (T : PropagationTree P x) :
    T.values domains ⊆ domains x := by
  intro a ha
  exact T.accepts_mem ((T.mem_values domains a).mp ha)

theorem values_closed {r : ℕ} {w : (Fin r → D) → D} {domains : Domains X D}
    (hdom : ∀ x, IsSubuniverse w (domains x : Set D))
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    {x : X} (T : PropagationTree P x) :
    IsSubuniverse w (T.values domains : Set D) := by
  intro a ha
  exact (T.mem_values domains _).mpr
    (T.accepts_closed hdom hconstraints a (fun i => (T.mem_values domains _).mp (ha i)))

end PropagationTree

end ImpDichotomy.CSP.ScopedInstance
