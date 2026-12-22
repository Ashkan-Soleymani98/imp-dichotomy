import ImpDichotomy.CSP.RenamedConstraintForks
import ImpDichotomy.CSP.ParentPairConstraints
import ImpDichotomy.CSP.NativeDomainExtensions

/-! # Actual smaller-domain row support under copying and reflexive links -/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X V : Type} {A : X → Type}

theorem Constraint.renamed_domain_support (c : Constraint X A)
    (parent : V → X) (rename : X → V) (hparent : ∀ x, parent (rename x) = x)
    (D : ∀ x, Set (A x))
    (hsupport : ∀ i, ∀ a ∈ D (c.scope i), ∃ t ∈ c.relation,
      (∀ q, t q ∈ D (c.scope q)) ∧ t i = a)
    (i : c.Index) (a : A (parent (rename (c.scope i))))
    (ha : a ∈ D (parent (rename (c.scope i)))) :
    ∃ t ∈ (c.renameVariables parent rename hparent).relation,
      (∀ q, t q ∈ D (parent (rename (c.scope q)))) ∧ t i = a := by
  let e := c.renameRowEquiv parent rename hparent
  obtain ⟨t, ht, htD, hti⟩ := hsupport i (castValue (hparent (c.scope i)) a)
    (castValue_mem_domains D (hparent (c.scope i)) a ha)
  refine ⟨e.symm t, ?_, ?_, ?_⟩
  · change e (e.symm t) ∈ c.relation
    simpa only [Equiv.apply_symm_apply] using ht
  · exact fun q => castValue_mem_domains D (hparent (c.scope q)).symm (t q) (htD q)
  · change castValue (hparent (c.scope i)).symm (t i) = a
    rw [hti, castValue_symm_left]

theorem parentPairConstraint_domain_support (parent : V → X) (x : X) (u v : V)
    (hu : parent u = x) (hv : parent v = x) {R : Set (A x × A x)}
    (href : ∀ b : A x, (b, b) ∈ R) (D : ∀ x, Set (A x))
    (i : Fin 2) (a : A (parent (![u, v] i))) (ha : a ∈ D (parent (![u, v] i))) :
    ∃ t ∈ (parentPairConstraint parent x u v hu hv R).relation,
      (∀ q, t q ∈ D (parent (![u, v] q))) ∧ t i = a := by
  have hp : ∀ q : Fin 2, parent (![u, v] q) = x := by
    intro q
    fin_cases q
    · exact hu
    · exact hv
  let b : A x := castValue (hp i) a
  let t : ∀ q : Fin 2, A (parent (![u, v] q)) := fun q => castValue (hp q).symm b
  refine ⟨t, ?_, ?_, ?_⟩
  · change (castValue hu (castValue (hp 0).symm b), castValue hv (castValue (hp 1).symm b)) ∈ R
    simpa only [castValue_symm_right] using href b
  · intro q
    exact castValue_mem_domains D (hp q).symm b (castValue_mem_domains D (hp i) a ha)
  · exact castValue_symm_left (hp i) a

end ImpDichotomy.CSP.Heterogeneous
