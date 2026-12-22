import ImpDichotomy.CSP.TreeDuality
import ImpDichotomy.CSP.AlgebraicReductions

/-!
# Compatible and subdirect solution relations of actual trees

The solution relation of a finite constraint tree is compatible. In a
one-consistent instance every current value at every copied variable
extends to a solution of the entire tree. These statements supply the
actual subdirect relation to which Zhuk Lemma 7.5 applies in Theorem 9.2.
-/

namespace ImpDichotomy.CSP.ScopedInstance.PropagationTree

open Algebra AlgebraicReductions

variable {X D : Type} {P : ScopedInstance X D}

theorem parent_mem_vars {x : X} (T : PropagationTree P x) (hx : x ∈ P.vars)
    (v : T.Variables) : T.parent v ∈ P.vars := by
  induction T with
  | leaf x => exact hx
  | node c hc root children ih =>
      obtain ⟨j, v⟩ := v
      exact ih j (P.scopes_subset c hc j.property) v

theorem solution_relation_closed {r : ℕ} {w : (Fin r → D) → D}
    {domains : Domains X D}
    (hdom : ∀ x, IsSubuniverse w (domains x : Set D))
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    {x : X} (T : PropagationTree P x) :
    IsSubuniverse (powerOperation w) {φ : T.Variables → D | T.IsSolution domains φ} := by
  induction T with
  | leaf x =>
      intro a ha
      exact hdom x (fun i => a i ()) ha
  | node c hc root children ih =>
      intro a ha
      constructor
      · exact hconstraints c hc (fun i j => a i ⟨j, (children j).rootVariable⟩)
          (fun i => (ha i).1)
      · intro j
        exact ih j (fun i v => a i ⟨j, v⟩) (fun i => (ha i).2 j)

/-- One-consistency extends a value at any copied variable, not merely at
the distinguished root. The assignment on the selected child is retained;
the other children are filled independently using constraint supports. -/
theorem exists_assignment_at {A : Domains X D}
    (hs : (P.withDomains A).IsOneConsistent) {x : X}
    (T : PropagationTree P x) (v : T.Variables) (a : D)
    (ha : a ∈ A (T.parent v)) :
    ∃ φ : T.Variables → D, T.IsSolution A φ ∧ φ v = a := by
  classical
  induction T generalizing a with
  | leaf x =>
      exact ⟨fun _ => a, ha, rfl⟩
  | node c hc root children ih =>
      obtain ⟨j, v⟩ := v
      obtain ⟨φj, hφj, hjv⟩ := ih j v a ha
      have hb : φj (children j).rootVariable ∈ A j.val := by
        simpa only [parent_rootVariable] using
          hφj.respects_domains (children j).rootVariable
      obtain ⟨u, hu, hadm, huj⟩ := hs c hc j _ hb
      have hfill (l : c.scope) : ∃ φ : (children l).Variables → D,
          (children l).IsSolution A φ ∧ φ (children l).rootVariable = u l :=
        ((children l).accepts_iff_exists_assignment A _).mp
          ((children l).accepts_of_oneConsistent (fun _ => Finset.Subset.refl _) hs (hadm l))
      choose ψ hψ hψroot using hfill
      let θ : (l : c.scope) → (children l).Variables → D := Function.update ψ j φj
      have hθ (l : c.scope) : (children l).IsSolution A (θ l) := by
        by_cases hlj : l = j
        · subst l
          simpa [θ] using hφj
        · simpa [θ, hlj] using hψ l
      have hθroot (l : c.scope) : θ l (children l).rootVariable = u l := by
        by_cases hlj : l = j
        · subst l
          simpa [θ] using huj.symm
        · simpa [θ, hlj] using hψroot l
      refine ⟨fun z => θ z.1 z.2, ⟨?_, hθ⟩, ?_⟩
      · change (fun l => θ l (children l).rootVariable) ∈ c.table
        simpa only [hθroot] using hu
      · simpa [θ] using hjv

/-- Binary common-term restrictions of all copied domains have a genuine
solution in every tree of a one-consistent instance. -/
theorem exists_solution_in_binary_restriction {r : ℕ} {w : (Fin r → D) → D}
    {A B : Domains X D} (term : AlgebraTerm r (Fin 2))
    (hs : (P.withDomains A).IsOneConsistent)
    (hA : ∀ x, IsSubuniverse w (A x : Set D))
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hBA : ∀ x, B x ⊆ A x) (hne : ∀ x ∈ P.vars, (B x).Nonempty)
    (hterm : ∀ x, AbsorbsWith w (A x : Set D) (B x : Set D) term)
    {x : X} (T : PropagationTree P x) (hx : x ∈ P.vars) :
    ∃ φ : T.Variables → D, T.IsSolution A φ ∧ ∀ v, φ v ∈ B (T.parent v) := by
  classical
  letI : Fintype T.Variables := Fintype.ofFinite _
  let R : Set (T.Variables → D) := {φ | T.IsSolution A φ}
  have hRne : R.Nonempty := by
    obtain ⟨b, hb⟩ := hne x hx
    obtain ⟨φ, hφ, _⟩ := (T.accepts_iff_exists_assignment A b).mp
      (T.accepts_of_oneConsistent (fun _ => Finset.Subset.refl _) hs (hBA x hb))
    exact ⟨φ, hφ⟩
  exact binary_restriction_nonempty term R hRne (T.solution_relation_closed hA hconstraints)
    (fun v => (A (T.parent v) : Set D)) (fun v => (B (T.parent v) : Set D))
    (fun v => hBA (T.parent v)) (fun v => hne _ (T.parent_mem_vars hx v))
    (fun v => hterm (T.parent v))
    (fun _ hφ v => hφ.respects_domains v)
    (fun v a ha => T.exists_assignment_at hs v a ha)

end ImpDichotomy.CSP.ScopedInstance.PropagationTree
