import ImpDichotomy.CSP.ProjectedMinimalSubdirect
import ImpDichotomy.CSP.ScopedUniformTreePaths

/-! # The two actual projected-instance branches in source 8.6

The original-domain counterpart of every reduced projected subinstance is
constructed explicitly. Original irreducibility gives either linkedness
or full displayed solution images. Universal original paths and their
literal reduced counterparts settle the first branch; the actual
fresh-private formula settles the second. The full-path preservation
input below is the precise remaining path lemma, discharged by the
minimal path-pair theorems in the final scoped adapter.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {P Q : ScopedInstance (Fin n) D} {w : (Fin r → D) → D}
  {A B : ClosedDomains (X := Fin n) w}

theorem DomainProjectionSources.linked_of_originalLift_linked
    (S : DomainProjectionSources P Q B.domains) (hvars : Q.vars⊆P.vars)
    (hdom : ∀ x∈Q.vars,Q.domains x=B.domains x)
    (hcycle : P.IsCycleConsistent) (hlinked : S.originalLift.IsLinked)
    (hpaths : ∀ x∈P.vars,∀ path : TreePath P x x,
      (∀ a∈P.domains x,∀ b∈P.domains x,path.Supports a b) →
        ∀ a∈B.domains x,∀ b∈B.domains x,(path.withDomains B.domains).Supports a b) :
    Q.IsLinked := by
  have hcycleLift := S.originalLift.projectedSubinstance_cycleConsistent P
    (S.originalLift_isProjected hvars) hcycle
  intro x hx a ha b hb
  have hxQ : x∈Q.vars := by obtain ⟨c,hc,hxc⟩ := hx; exact Q.scopes_subset c hc hxc
  let x' : Q.vars := ⟨x,hxQ⟩
  have hxLift : S.originalLift.Occurs x := (S.originalLift_occurs x).mpr hx
  obtain ⟨universal,huniversal⟩ := hlinked.exists_full_treePath hcycleLift x' hxLift
  obtain ⟨original,reduced,hA,hB⟩ := S.originalLift_path hdom universal hxQ hxQ
  have horiginal : ∀ c∈P.domains x,∀ d∈P.domains x,original.Supports c d :=
    fun c hc d hd => (hA c d).mpr (huniversal c hc d hd)
  have haB : a∈B.domains x := hdom x hxQ ▸ ha
  have hbB : b∈B.domains x := hdom x hxQ ▸ hb
  have hred := (hB a b).mp (hpaths x (hvars hxQ) original horiginal a haB b hbB)
  obtain ⟨coded,hcoded⟩ := reduced.exists_coded hxQ hxQ
  exact Q.coded_pathSupports_valueConnected coded ((hcoded a b).mpr hred)

theorem IsMinimalReductionOfType.irreducible_of_full_path_preservation
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P kind A B)
    (hA : A.domains=P.domains) (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hP : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (hsol : (P.withDomains B.domains).Solutions.Nonempty)
    (hpaths : ∀ x∈P.vars,∀ path : TreePath P x x,
      (∀ a∈P.domains x,∀ b∈P.domains x,path.Supports a b) →
        ∀ a∈B.domains x,∀ b∈B.domains x,(path.withDomains B.domains).Supports a b) :
    (P.withDomains B.domains).IsIrreducible := by
  intro Q hproj
  by_cases hfrag : Q.IsFragmented
  · exact Or.inl hfrag
  let S := DomainProjectionSources.ofProjected P Q B.domains hproj
  have hvars : Q.vars⊆P.vars := hproj.1
  have hdom : ∀ x∈Q.vars,Q.domains x=B.domains x := hproj.2.1
  rcases S.originalLift_linked_or_subdirect hvars hirr hfrag with hlinked | hsub
  · exact Or.inr (Or.inl (S.linked_of_originalLift_linked hvars hdom hcycle hlinked hpaths))
  · have hQsat : Q.Solutions.Nonempty := by
      obtain ⟨a,ha⟩ := hsol
      exact ⟨Q.subinstanceAssignment (P.withDomains B.domains) hproj a,
        Q.projectedSubinstance_preserves_solution (P.withDomains B.domains) hproj ha⟩
    refine Or.inr (Or.inr ?_)
    by_cases hkind : kind=.pc
    · subst kind
      exact S.subdirect_of_minimal_pc hmin hA hvars hdom hw hcycle.oneConsistent hP hsub hQsat
    · exact S.subdirect_of_minimal_nonPC hmin hkind hA hvars hdom hw hr hP hsub hQsat

end ImpDichotomy.CSP.ScopedInstance
