import ImpDichotomy.Algebra.HomomorphismKernels

/-! # Quotient labels transported through an actual subdirect relation

For a compatible subdirect relation whose left forks lie in a congruence,
each right element has a well-defined left quotient label. The label is
an actual onto operation homomorphism, with an actual equality kernel.
This is the elementary quotient transport used in Zhuk Theorem 9.4.
-/

namespace ImpDichotomy.Algebra

variable {A B : Type} {r : ℕ} {u : (Fin r → A) → A} {v : (Fin r → B) → B}
    {R : Set (A × B)}

noncomputable def quotientLabelHom
    (hR : CompatibleRelation u v R) (hsub : IsSubdirect R)
    (c : OperationCongruence u)
    (hfork : ∀ a a' b, (a,b) ∈ R → (a',b) ∈ R → c.setoid.r a a') :
    OperationHom v c.quotientOperation := by
  classical
  let lift : B → A := fun b => Classical.choose (hsub.2 b)
  have hlift : ∀ b, (lift b,b) ∈ R := fun b => Classical.choose_spec (hsub.2 b)
  refine ⟨fun b => c.quotientHom (lift b), ?_⟩
  intro b
  rw [← c.quotientHom.map_operation]
  exact Quotient.sound (hfork _ _ _ (hlift (v b)) (hR (lift ∘ b) b (fun i => hlift (b i))))

theorem quotientLabelHom_eq_of_mem
    (hR : CompatibleRelation u v R) (hsub : IsSubdirect R)
    (c : OperationCongruence u)
    (hfork : ∀ a a' b, (a,b) ∈ R → (a',b) ∈ R → c.setoid.r a a')
    {a : A} {b : B} (hab : (a,b) ∈ R) :
    quotientLabelHom hR hsub c hfork b = c.quotientHom a := by
  apply Quotient.sound
  exact hfork _ _ b (Classical.choose_spec (hsub.2 b)) hab

theorem quotientLabelHom_surjective
    (hR : CompatibleRelation u v R) (hsub : IsSubdirect R)
    (c : OperationCongruence u)
    (hfork : ∀ a a' b, (a,b) ∈ R → (a',b) ∈ R → c.setoid.r a a') :
    Function.Surjective (quotientLabelHom hR hsub c hfork) := by
  intro q
  obtain ⟨a, rfl⟩ := c.quotientHom_surjective q
  obtain ⟨b, hab⟩ := hsub.1 a
  exact ⟨b, quotientLabelHom_eq_of_mem hR hsub c hfork hab⟩

theorem quotientLabelHom_fiber_iff
    (hR : CompatibleRelation u v R) (hsub : IsSubdirect R)
    (c : OperationCongruence u)
    (hfork : ∀ a a' b, (a,b) ∈ R → (a',b) ∈ R → c.setoid.r a a')
    (a : A) (b : B) :
    quotientLabelHom hR hsub c hfork b = c.quotientHom a ↔
      ∃ a', c.setoid.r a a' ∧ (a',b) ∈ R := by
  constructor
  · intro h
    exact ⟨Classical.choose (hsub.2 b), c.setoid.symm (Quotient.exact h),
      Classical.choose_spec (hsub.2 b)⟩
  · rintro ⟨a', haa', ha'b⟩
    exact (quotientLabelHom_eq_of_mem hR hsub c hfork ha'b).trans (Quotient.sound (c.setoid.symm haa'))

theorem quotientLabelHom_kernel_iff
    (hR : CompatibleRelation u v R) (hsub : IsSubdirect R)
    (c : OperationCongruence u)
    (hfork : ∀ a a' b, (a,b) ∈ R → (a',b) ∈ R → c.setoid.r a a')
    (b b' : B) :
    (quotientLabelHom hR hsub c hfork).kernelCongruence.setoid.r b b' ↔
      ∃ a a', (a,b) ∈ R ∧ (a',b') ∈ R ∧ c.setoid.r a a' := by
  constructor
  · intro h
    exact ⟨Classical.choose (hsub.2 b), Classical.choose (hsub.2 b'),
      Classical.choose_spec (hsub.2 b), Classical.choose_spec (hsub.2 b'), Quotient.exact h⟩
  · rintro ⟨a,a',hab,ha'b',haa'⟩
    change quotientLabelHom hR hsub c hfork b = quotientLabelHom hR hsub c hfork b'
    rw [quotientLabelHom_eq_of_mem hR hsub c hfork hab,
      quotientLabelHom_eq_of_mem hR hsub c hfork ha'b']
    exact Quotient.sound haa'

end ImpDichotomy.Algebra
