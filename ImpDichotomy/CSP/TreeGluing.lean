import ImpDichotomy.CSP.TreeRelations

/-!
# Actual tree-assignment gluing at one constraint

Selected child assignments are retained in full. The remaining children
are independent fresh copies and are filled by one-consistency. The
two-child form uses one actual constraint tuple connecting their roots.
-/

namespace ImpDichotomy.CSP.ScopedInstance.PropagationTree

variable {X D : Type} {P : ScopedInstance X D} {domains : Domains X D}

theorem extend_child_solution
    (hs : (P.withDomains domains).IsOneConsistent)
    (c : ScopedConstraint X D) (hc : c ∈ P.constraints) (root : c.scope)
    (children : (j : c.scope) → PropagationTree P j.val)
    (j : c.scope) (φj : (children j).Variables → D)
    (hφj : (children j).IsSolution domains φj) :
    ∃ φ : (PropagationTree.node c hc root children).Variables → D,
      (PropagationTree.node c hc root children).IsSolution domains φ ∧
      ∀ v, φ ⟨j, v⟩ = φj v := by
  classical
  have hb : φj (children j).rootVariable ∈ domains j.val := by
    simpa only [parent_rootVariable] using hφj.respects_domains (children j).rootVariable
  obtain ⟨u, hu, hdom, huj⟩ := hs c hc j _ hb
  have hfill (l : c.scope) : ∃ φ : (children l).Variables → D,
      (children l).IsSolution domains φ ∧ φ (children l).rootVariable = u l :=
    ((children l).accepts_iff_exists_assignment domains _).mp
      ((children l).accepts_of_oneConsistent (fun _ => Finset.Subset.refl _) hs (hdom l))
  choose ψ hψ hψroot using hfill
  let θ : (l : c.scope) → (children l).Variables → D := Function.update ψ j φj
  have hθ (l : c.scope) : (children l).IsSolution domains (θ l) := by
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
  · intro v
    simp [θ]

theorem extend_two_child_solutions
    (hs : (P.withDomains domains).IsOneConsistent)
    (c : ScopedConstraint X D) (hc : c ∈ P.constraints) (root : c.scope)
    (children : (j : c.scope) → PropagationTree P j.val)
    (j l : c.scope) (hjl : j ≠ l)
    (u : c.scope → D) (hu : u ∈ c.table) (hdom : ∀ q, u q ∈ domains q.val)
    (φj : (children j).Variables → D) (hφj : (children j).IsSolution domains φj)
    (φl : (children l).Variables → D) (hφl : (children l).IsSolution domains φl)
    (hjroot : φj (children j).rootVariable = u j)
    (hlroot : φl (children l).rootVariable = u l) :
    ∃ φ : (PropagationTree.node c hc root children).Variables → D,
      (PropagationTree.node c hc root children).IsSolution domains φ ∧
      (∀ v, φ ⟨j, v⟩ = φj v) ∧ ∀ v, φ ⟨l, v⟩ = φl v := by
  classical
  have hfill (q : c.scope) : ∃ φ : (children q).Variables → D,
      (children q).IsSolution domains φ ∧ φ (children q).rootVariable = u q :=
    ((children q).accepts_iff_exists_assignment domains _).mp
      ((children q).accepts_of_oneConsistent (fun _ => Finset.Subset.refl _) hs (hdom q))
  choose ψ hψ hψroot using hfill
  let θ : (q : c.scope) → (children q).Variables → D :=
    Function.update (Function.update ψ j φj) l φl
  have hθ (q : c.scope) : (children q).IsSolution domains (θ q) := by
    by_cases hql : q = l
    · subst q
      simpa [θ] using hφl
    · by_cases hqj : q = j
      · subst q
        simpa [θ, hjl] using hφj
      · simpa [θ, hql, hqj] using hψ q
  have hθroot (q : c.scope) : θ q (children q).rootVariable = u q := by
    by_cases hql : q = l
    · subst q
      simpa [θ] using hlroot
    · by_cases hqj : q = j
      · subst q
        simpa [θ, hjl] using hjroot
      · simpa [θ, hql, hqj] using hψroot q
  refine ⟨fun z => θ z.1 z.2, ⟨?_, hθ⟩, ?_, ?_⟩
  · change (fun q => θ q (children q).rootVariable) ∈ c.table
    simpa only [hθroot] using hu
  · intro v
    simp [θ, hjl]
  · intro v
    simp [θ]

end ImpDichotomy.CSP.ScopedInstance.PropagationTree
