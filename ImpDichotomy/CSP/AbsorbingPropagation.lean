import ImpDichotomy.CSP.TreeAbsorption

/-!
# The absorbing branch of the next-reduction theorem

This proves the absorbing branch of Zhuk Theorem 9.2 directly from finite
tree propagation and the binary fold of Lemma 7.5. In fact one-consistency
suffices for this branch. The same actual binary term absorbs every output
domain into its original domain; the output domains are nonempty at every
actual variable. No solution-preservation theorem for nonlinear reductions
is assumed here.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [Fintype D] {r : ℕ}

theorem exists_oneConsistent_absorbing_reduction (P : ScopedInstance X D)
    {w : (Fin r → D) → D} (A B : Domains X D) (term : AlgebraTerm r (Fin 2))
    (hs : (P.withDomains A).IsOneConsistent)
    (hA : ∀ x, IsSubuniverse w (A x : Set D))
    (hB : ∀ x, IsSubuniverse w (B x : Set D))
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hBA : ∀ x, B x ⊆ A x) (hne : ∀ x ∈ P.vars, (B x).Nonempty)
    (hterm : ∀ x, AbsorbsWith w (A x : Set D) (B x : Set D) term) :
    ∃ G : Domains X D,
      (∀ x, G x ⊆ B x) ∧ (P.withDomains G).IsOneConsistent ∧
      (P.withDomains G).NonemptyDomains ∧
      (∀ x, IsSubuniverse w (G x : Set D)) ∧
      ∀ x, AbsorbsWith w (A x : Set D) (G x : Set D) term := by
  classical
  obtain ⟨F, hsub, hG, _⟩ := P.exists_greatest_tree_supported_domains B
  refine ⟨F.domains B, hsub, hG, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha⟩ := (F x).accepts_nonempty_binary_restriction term hs hA hconstraints
      hBA hne hterm hx
    exact ⟨a, (PropagationTree.mem_values B _ _).mpr ha⟩
  · intro x
    exact (F x).values_closed hB hconstraints
  · intro x a ha j hj
    apply (PropagationTree.mem_values B _ _).mpr
    exact (F x).accepts_absorbsWith term hBA hterm hconstraints a
      (fun i => (F x).accepts_of_oneConsistent (fun _ => Finset.Subset.refl _) hs (ha i))
      j (fun i hij => (PropagationTree.mem_values B _ _).mp (hj i hij))

/-- The output carries actual binary absorbing-subuniverse certificates,
all witnessed by the common term of the theorem above. -/
theorem exists_oneConsistent_binaryAbsorbs (P : ScopedInstance X D)
    {w : (Fin r → D) → D} (A B : Domains X D) (term : AlgebraTerm r (Fin 2))
    (hs : (P.withDomains A).IsOneConsistent)
    (hA : ∀ x, IsSubuniverse w (A x : Set D))
    (hB : ∀ x, IsSubuniverse w (B x : Set D))
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hBA : ∀ x, B x ⊆ A x) (hne : ∀ x ∈ P.vars, (B x).Nonempty)
    (hterm : ∀ x, AbsorbsWith w (A x : Set D) (B x : Set D) term) :
    ∃ G : Domains X D,
      (∀ x, G x ⊆ B x) ∧ (P.withDomains G).IsOneConsistent ∧
      (P.withDomains G).NonemptyDomains ∧
      ∀ x, BinaryAbsorbs w (A x : Set D) (G x : Set D) := by
  obtain ⟨G, hGB, hGs, hGne, hGclosed, hGterm⟩ :=
    P.exists_oneConsistent_absorbing_reduction A B term hs hA hB hconstraints hBA hne hterm
  exact ⟨G, hGB, hGs, hGne, fun x =>
    ⟨fun _ ha => hBA x (hGB x ha), hA x, hGclosed x, term, hGterm x⟩⟩

end ImpDichotomy.CSP.ScopedInstance
