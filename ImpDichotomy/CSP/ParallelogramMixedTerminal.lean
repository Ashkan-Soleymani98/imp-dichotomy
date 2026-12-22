import ImpDichotomy.CSP.ParallelogramMixedProjections

/-! # Terminal shared-boundary merging on actual mixed history domains

The body and replacement solutions may disagree internally. Singleton
shared free domains force exactly the boundary agreement required to
recover a solution of the literal original whole system.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem mixed_terminal_whole_solution
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (T : ReductionStrategy (mixedSystem U V free corners).toScoped w)
    (hsingle : ∀ x : free,((T.stages (Fin.last T.length)).domains (.inl x.val)).card≤1)
    (hbody : (U.toScoped.withDomains
      ((T.stages (Fin.last T.length)).originalPart free).domains).Solutions.Nonempty)
    (hreplace : ((replacement U V free corners).toScoped.withDomains
      ((T.stages (Fin.last T.length)).replacementPart free).domains).Solutions.Nonempty) :
    ((whole U V).toScoped.withDomains
      ((T.stages (Fin.last T.length)).originalPart free).domains).Solutions.Nonempty := by
  let E := T.stages (Fin.last T.length)
  have hsub : ∀ y,E.domains y⊆A (mixedParent free y) := T.stage_subset_original (Fin.last T.length)
  have hsubR : ∀ z,(E.replacementPart free).domains z⊆A (parent free z) := by
    intro z
    have h := hsub (replacementEmbedding free z)
    simpa only [mixedParent_embedding] using h
  obtain ⟨u,hu⟩ := (U.toScoped_withDomains_solutions_nonempty_iff
    (E.originalPart free).domains (fun x => hsub (.inl x))).mp hbody
  obtain ⟨v,hv⟩ := ((replacement U V free corners).toScoped_withDomains_solutions_nonempty_iff
    (E.replacementPart free).domains hsubR).mp hreplace
  have hv' : v∈(replacement U V free corners).restrictedSolutions
      (replacementDomains (A := fun x => (A x : Set D)) free
        (fun y => {a : (A (mixedParent free y) : Set D) | a.val∈E.domains y})) := by
    rw [projected_replacement_relative]
    exact hv
  have hsingle' : ∀ x : free,
      (originalDomains (A := fun x => (A x : Set D)) free
        (fun y => {a : (A (mixedParent free y) : Set D) | a.val∈E.domains y}) x.val).Subsingleton := by
    intro x a ha b hb
    apply Subtype.ext
    exact (Finset.card_le_one.mp (hsingle x)) a.val ha b.val hb
  have hwhole := whole_solution_of_singleton_boundary U V free hV corners
    (fun y => {a : (A (mixedParent free y) : Set D) | a.val∈E.domains y}) hsingle' u hu v hv'
  exact ((whole U V).toScoped_withDomains_solutions_nonempty_iff
    (E.originalPart free).domains (fun x => hsub (.inl x))).mpr ⟨u,hwhole⟩

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
