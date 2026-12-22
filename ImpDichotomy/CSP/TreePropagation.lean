import ImpDichotomy.CSP.PropagationTrees

/-!
# Terminating constraint propagation with concrete tree witnesses

The proof of Zhuk Lemma 9.1 uses a finite decreasing propagation procedure.
Here every update replaces a root tree by one actual constraint occurrence
with fresh copies of the previous trees at all positions. The finite sum
of current domain cardinalities decreases at every unsupported value.

One-consistency alone is allowed to have empty domains in the existing
scoped-instance API. The final nonempty/empty alternative is stated
separately, so that an empty propagation result is never presented as a
nonempty reduction. False nullary constraints are also treated separately.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {X D : Type} [DecidableEq X] [Fintype D]

abbrev PropagationFamily (P : ScopedInstance X D) := (x : X) → PropagationTree P x

namespace PropagationFamily

variable {P : ScopedInstance X D}

noncomputable def domains (F : PropagationFamily P) (top : Domains X D) : Domains X D :=
  fun x => (F x).values top

omit [DecidableEq X] in
theorem domains_subset (F : PropagationFamily P) (top : Domains X D) (x : X) :
    F.domains top x ⊆ top x := (F x).values_subset top

noncomputable def advance (F : PropagationFamily P) (c : ScopedConstraint X D)
    (hc : c ∈ P.constraints) (root : c.scope) : PropagationFamily P :=
  Function.update F root.val (.node c hc root (fun j => F j.val))

omit [Fintype D] in
@[simp] theorem advance_root (F : PropagationFamily P) (c : ScopedConstraint X D)
    (hc : c ∈ P.constraints) (root : c.scope) :
    F.advance c hc root root.val = .node c hc root (fun j => F j.val) := by
  simp [advance]

omit [Fintype D] in
theorem advance_ne (F : PropagationFamily P) (c : ScopedConstraint X D)
    (hc : c ∈ P.constraints) (root : c.scope) {x : X} (hx : x ≠ root.val) :
    F.advance c hc root x = F x := by
  simp [advance, hx]

theorem advance_domains_subset (F : PropagationFamily P) (top : Domains X D)
    (c : ScopedConstraint X D) (hc : c ∈ P.constraints) (root : c.scope) (x : X) :
    (F.advance c hc root).domains top x ⊆ F.domains top x := by
  intro a ha
  by_cases hx : x = root.val
  · subst x
    have hnode : (PropagationTree.node c hc root (fun j => F j.val)).Accepts top a := by
      simpa only [domains, advance_root, PropagationTree.mem_values] using ha
    obtain ⟨u, _, hur, hchildren⟩ := hnode
    exact (PropagationTree.mem_values top (F root.val) a).mpr (hur ▸ hchildren root)
  · simpa only [domains, advance_ne F c hc root hx] using ha

theorem not_mem_advance_of_unsupported (F : PropagationFamily P) (top : Domains X D)
    (c : ScopedConstraint X D) (hc : c ∈ P.constraints) (root : c.scope) (a : D)
    (hbad : ¬ ∃ u ∈ c.table, c.Admissible (F.domains top) u ∧ u root = a) :
    a ∉ (F.advance c hc root).domains top root.val := by
  intro ha
  have hnode : (PropagationTree.node c hc root (fun j => F j.val)).Accepts top a := by
    simpa only [domains, advance_root, PropagationTree.mem_values] using ha
  obtain ⟨u, hu, hur, hchildren⟩ := hnode
  exact hbad ⟨u, hu, fun j => (PropagationTree.mem_values top _ _).mpr (hchildren j), hur⟩

noncomputable def mass (F : PropagationFamily P) (top : Domains X D) : ℕ :=
  ∑ x ∈ P.vars, (F.domains top x).card

theorem mass_advance_lt (F : PropagationFamily P) (top : Domains X D)
    (c : ScopedConstraint X D) (hc : c ∈ P.constraints) (root : c.scope) (a : D)
    (ha : a ∈ F.domains top root.val)
    (hbad : ¬ ∃ u ∈ c.table, c.Admissible (F.domains top) u ∧ u root = a) :
    (F.advance c hc root).mass top < F.mass top := by
  classical
  apply Finset.sum_lt_sum
  · intro x hx
    exact Finset.card_le_card (F.advance_domains_subset top c hc root x)
  · refine ⟨root.val, P.scopes_subset c hc root.property, Finset.card_lt_card ?_⟩
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨F.advance_domains_subset top c hc root root.val, ?_⟩
    intro heq
    exact F.not_mem_advance_of_unsupported top c hc root a hbad (heq.symm ▸ ha)

/-- Propagation terminates with supported domains. The output is still an
actual family of finite rooted trees, not only a fixed point of an abstract
monotone operator. -/
theorem exists_supported (top : Domains X D) (F : PropagationFamily P) :
    ∃ G : PropagationFamily P,
      (∀ x, G.domains top x ⊆ F.domains top x) ∧
      (P.withDomains (G.domains top)).IsOneConsistent := by
  classical
  suffices h : ∀ m, ∀ F : PropagationFamily P, F.mass top = m →
      ∃ G : PropagationFamily P,
        (∀ x, G.domains top x ⊆ F.domains top x) ∧
        (P.withDomains (G.domains top)).IsOneConsistent from h _ F rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro F hmass
      by_cases hs : (P.withDomains (F.domains top)).IsOneConsistent
      · exact ⟨F, fun _ => Finset.Subset.refl _, hs⟩
      · change ¬ (∀ c ∈ P.constraints, c.IsSubdirect (F.domains top)) at hs
        simp only [ScopedConstraint.IsSubdirect, not_forall] at hs
        obtain ⟨c, hc, root, a, ha, hbad⟩ := hs
        have hlt : (F.advance c hc root).mass top < m :=
          hmass ▸ F.mass_advance_lt top c hc root a ha hbad
        obtain ⟨G, hGF, hG⟩ := ih _ hlt (F.advance c hc root) rfl
        exact ⟨G, fun x => (hGF x).trans (F.advance_domains_subset top c hc root x), hG⟩

omit [DecidableEq X] in
/-- Every one-consistent domain family inside `top` survives every tree.
In particular, the supported output of propagation is the greatest such
family, including when some of its domains are empty. -/
theorem contains_oneConsistent (F : PropagationFamily P) {top A : Domains X D}
    (hsub : ∀ x, A x ⊆ top x) (hA : (P.withDomains A).IsOneConsistent) (x : X) :
    A x ⊆ F.domains top x := by
  intro a ha
  exact (PropagationTree.mem_values top _ _).mpr
    ((F x).accepts_of_oneConsistent hsub hA ha)

end PropagationFamily

/-- The finite tree propagation endpoint, prior to choosing a structural
absorbing/central/PC type for the next reduction. -/
theorem exists_greatest_tree_supported_domains (P : ScopedInstance X D)
    (top : Domains X D) : ∃ F : PropagationFamily P,
      (∀ x, F.domains top x ⊆ top x) ∧
      (P.withDomains (F.domains top)).IsOneConsistent ∧
      ∀ A : Domains X D, (∀ x, A x ⊆ top x) →
        (P.withDomains A).IsOneConsistent → ∀ x, A x ⊆ F.domains top x := by
  obtain ⟨F, _, hs⟩ := PropagationFamily.exists_supported top
    (fun x => PropagationTree.leaf x : PropagationFamily P)
  exact ⟨F, F.domains_subset top, hs, fun A hsub hA => F.contains_oneConsistent hsub hA⟩

end ImpDichotomy.CSP.ScopedInstance
