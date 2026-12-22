import ImpDichotomy.CSP.StructuralFamilyPullbacks

/-! # Restriction of common-term absorbing and central coordinate families -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {I : Type} {A : I → Type} {r : ℕ}

theorem UniformStructuralFamily.restrict_absorbing
    {w : ∀ i, (Fin r → A i) → A i} {C E : ∀ i, Set (A i)}
    (hC : UniformStructuralFamily .absorbing w C) (hE : ∀ i, IsSubuniverse (w i) (E i)) :
    UniformStructuralFamily .absorbing (fun i => restrictedOperation (hE i))
      (fun i => {e : E i | e.val ∈ C i}) := by
  obtain ⟨hclosed, term, hterm⟩ := hC
  refine ⟨?_, term, ?_⟩
  · intro i args hargs
    exact hclosed i (fun j => (args j).val) hargs
  · intro i args _ exception hgood
    change (term.eval (restrictedOperation (hE i)) args).val ∈ C i
    rw [eval_restrictedOperation]
    exact hterm i _ (fun _ => trivial) exception hgood

theorem UniformStructuralFamily.restrict_central
    {w : ∀ i, (Fin r → A i) → A i} {C E : ∀ i, Set (A i)}
    (hC : UniformStructuralFamily .central w C) (hE : ∀ i, IsSubuniverse (w i) (E i))
    (hne : ∀ i, (E i ∩ C i).Nonempty) :
    UniformStructuralFamily .central (fun i => restrictedOperation (hE i))
      (fun i => {e : E i | e.val ∈ C i}) :=
  fun i => (hC i).restrict_of_nonempty (hE i) (hne i)

end ImpDichotomy.CSP.AlgebraicReductions
