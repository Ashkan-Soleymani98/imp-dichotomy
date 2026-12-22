import ImpDichotomy.CSP.TreeRelations

/-!
# Common-term absorption through concrete tree formulas

These are the tree instances of Zhuk Lemma 7.1 and Corollary 7.1.2.
The absorbing term is a supplied actual syntactic term, and the constraint
tuples witnessing existential quantifiers are combined by that same term.
-/

namespace ImpDichotomy.CSP.ScopedInstance.PropagationTree

open Algebra AlgebraicReductions

variable {X D I : Type} {P : ScopedInstance X D}

theorem IsSolution.change_domains {A B : Domains X D} {x : X}
    {T : PropagationTree P x} {φ : T.Variables → D} (hφ : T.IsSolution A φ)
    (hB : ∀ v, φ v ∈ B (T.parent v)) : T.IsSolution B φ := by
  induction T with
  | leaf x => exact hB ()
  | node c hc root children ih =>
      exact ⟨hφ.1, fun j => ih j (hφ.2 j) (fun v => hB ⟨j, v⟩)⟩

theorem accepts_absorbsWith {r : ℕ} {w : (Fin r → D) → D}
    {A B : Domains X D} (term : AlgebraTerm r I)
    (hBA : ∀ x, B x ⊆ A x)
    (hterm : ∀ x, AbsorbsWith w (A x : Set D) (B x : Set D) term)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    {x : X} (T : PropagationTree P x) :
    AbsorbsWith w {a | T.Accepts A a} {a | T.Accepts B a} term := by
  classical
  induction T with
  | leaf x => exact hterm x
  | node c hc root children ih =>
      intro a ha j hj
      have hw (i : I) : ∃ u ∈ c.table, u root = a i ∧
          (∀ l, (children l).Accepts A (u l)) ∧
          (i ≠ j → ∀ l, (children l).Accepts B (u l)) := by
        by_cases hij : i = j
        · obtain ⟨u, hu, hur, hchildren⟩ := ha i
          exact ⟨u, hu, hur, hchildren, fun hne => (hne hij).elim⟩
        · obtain ⟨u, hu, hur, hchildren⟩ := hj i hij
          exact ⟨u, hu, hur, fun l => (children l).accepts_mono hBA (hchildren l),
            fun _ => hchildren⟩
      choose u hu hur hchildrenA hchildrenB using hw
      refine ⟨fun l => term.eval w (fun i => u i l), ?_, ?_, ?_⟩
      · have h := (hconstraints c hc).term_mem term u hu
        have heval := funext (eval_powerOperation w term u)
        exact heval ▸ h
      · exact congrArg (fun f : I → D => term.eval w f) (funext hur)
      · intro l
        exact ih l (fun i => u i l) (fun i => hchildrenA i l) j
          (fun i hij => hchildrenB i hij l)

theorem accepts_nonempty_binary_restriction {r : ℕ} {w : (Fin r → D) → D}
    {A B : Domains X D} (term : AlgebraTerm r (Fin 2))
    (hs : (P.withDomains A).IsOneConsistent)
    (hA : ∀ x, IsSubuniverse w (A x : Set D))
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hBA : ∀ x, B x ⊆ A x) (hne : ∀ x ∈ P.vars, (B x).Nonempty)
    (hterm : ∀ x, AbsorbsWith w (A x : Set D) (B x : Set D) term)
    {x : X} (T : PropagationTree P x) (hx : x ∈ P.vars) :
    ∃ a, T.Accepts B a := by
  obtain ⟨φ, hφ, hφB⟩ := T.exists_solution_in_binary_restriction term hs hA hconstraints
    hBA hne hterm hx
  exact (T.has_solution_iff B).mp ⟨φ, hφ.change_domains hφB⟩

end ImpDichotomy.CSP.ScopedInstance.PropagationTree
