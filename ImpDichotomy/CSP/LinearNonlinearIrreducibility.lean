import ImpDichotomy.CSP.LinearNonlinearConsistency
import ImpDichotomy.CSP.MinimalProjectedIrreducibility

/-! # Irreducibility after algebraic minimal linear restriction

This is the actual linear branch of source8.6 with its binary-absorber
guard, without the extra center-priority guard of an ordinary strategy.
The linked branch uses actual full paths; the other branch uses the
original projected counterpart and its fresh-private relation.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Relations

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D}

theorem AlgebraicMinimalLinearReduction.subdirect_projected
    {X : Type} [DecidableEq X] {P Q : ScopedInstance X D}
    {A B : ClosedDomains (X := X) w} (h : AlgebraicMinimalLinearReduction P A B)
    (S : DomainProjectionSources P Q B.domains)
    (hA : A.domains=P.domains) (hvars : Q.vars⊆P.vars)
    (hdom : ∀ x∈Q.vars,Q.domains x=B.domains x) (hr : 2≤r)
    (hP : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hsub : S.originalLift.HasSubdirectSolutions) (hsat : Q.Solutions.Nonempty) :
    Q.HasSubdirectSolutions := by
  classical
  let Ac:=A.copy S.privateParent
  let Bc:=B.copy S.privateParent
  have hBA : Ac.subset Bc:=fun y => h.subset (S.privateParent y)
  have hne:=S.privateRows_restriction_nonempty A.domains h.subset hdom hsat
  have hclosed:=S.privateRows_closed A hP
  have hinside : ∀ f∈S.privateRows A.domains,∀ y,f y∈Ac.domains y:=fun _ hp => hp.2
  intro x b hb
  have hbB : b∈B.domains x.val:=hdom x.val x.property ▸ hb
  have honto : ∀ a∈Ac.domains (.inl x),∃ f∈S.privateRows A.domains,f (.inl x)=a:=
    S.privateRows_common_onto A.domains hA hsub x
  have hfull:=Ac.minimal_linear_coordinateImage Bc hBA hr hclosed hinside
    (fun y => (h.minimal _ (S.privateParent_mem_original hvars y)).2.1)
    hne (.inl x) honto (h.no_binary x.val (hvars x.property))
    (h.minimal x.val (hvars x.property))
  have hbImage : b∈restrictedCoordinateImage (S.privateRows A.domains)
      (fun y => (Bc.domains y : Set D)) (.inl x):=hfull.symm ▸ hbB
  obtain ⟨f,hf,hfB,hfx⟩:=hbImage
  exact ⟨fun z => f (.inl z),S.privateRows_restricted_solution A.domains hdom hf hfB,hfx⟩

theorem AlgebraicMinimalLinearReduction.irreducible_of_solutions
    {P : ScopedInstance (Fin n) D} {A B : ClosedDomains (X := Fin n) w}
    (h : AlgebraicMinimalLinearReduction P A B) (hA : A.domains=P.domains)
    (hid : IsIdempotent w) (hr : 2≤r)
    (hP : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (hsol : (P.withDomains B.domains).Solutions.Nonempty) :
    (P.withDomains B.domains).IsIrreducible := by
  have hpaths : ∀ x∈P.vars,∀ path : TreePath P x x,
      (∀ a∈P.domains x,∀ b∈P.domains x,path.Supports a b) →
        ∀ a∈B.domains x,∀ b∈B.domains x,(path.withDomains B.domains).Supports a b := by
    intro x hx path hfull
    obtain ⟨coded,hcoded⟩:=path.exists_coded_uniform hx hx
    have hfullCoded : ∀ a∈P.codedDomains ⟨x,hx⟩,∀ b∈P.codedDomains ⟨x,hx⟩,
        coded.Supports P.codedDomains a b := by
      intro a ha b hb
      apply (hcoded P.domains a b).mpr
      simpa only [TreePath.withDomains_self] using hfull a ha b hb
    intro a ha b hb
    exact (hcoded B.domains a b).mp
      (h.coded_full_pair_preservation hA hid hr hP hsol coded hfullCoded a ha b hb)
  intro Q hproj
  by_cases hfrag : Q.IsFragmented
  · exact Or.inl hfrag
  let S:=DomainProjectionSources.ofProjected P Q B.domains hproj
  have hvars : Q.vars⊆P.vars:=hproj.1
  have hdom : ∀ x∈Q.vars,Q.domains x=B.domains x:=hproj.2.1
  rcases S.originalLift_linked_or_subdirect hvars hirr hfrag with hlinked | hsub
  · exact Or.inr (Or.inl (S.linked_of_originalLift_linked hvars hdom hcycle hlinked hpaths))
  · have hQsat : Q.Solutions.Nonempty := by
      obtain ⟨a,ha⟩:=hsol
      exact ⟨Q.subinstanceAssignment (P.withDomains B.domains) hproj a,
        Q.projectedSubinstance_preserves_solution (P.withDomains B.domains) hproj ha⟩
    exact Or.inr (Or.inr (h.subdirect_projected S hA hvars hdom hr hP hsub hQsat))

theorem AlgebraicMinimalLinearReduction.consistency_of_solutions
    {P : ScopedInstance (Fin n) D} {A B : ClosedDomains (X := Fin n) w}
    (h : AlgebraicMinimalLinearReduction P A B) (hA : A.domains=P.domains)
    (hid : IsIdempotent w) (hr : 2≤r)
    (hP : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (hsol : (P.withDomains B.domains).Solutions.Nonempty) :
    (P.withDomains B.domains).IsCycleConsistent ∧ (P.withDomains B.domains).IsIrreducible :=
  ⟨h.cycleConsistent_of_solutions hA hr hP hcycle hsol,
    h.irreducible_of_solutions hA hid hr hP hcycle hirr hsol⟩

end ImpDichotomy.CSP.ScopedInstance
