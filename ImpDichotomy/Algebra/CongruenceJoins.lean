import ImpDichotomy.Algebra.MaximalCongruences
import ImpDichotomy.Algebra.HomomorphismKernels

/-!
# Concrete joins and quotient factor maps

The join relation is the reflexive transitive closure of the composition
of the two congruences. Composition is compatible and reflexive, so the
already checked finite-path compatibility lemma applies. Saturation is
proved on actual paths; it is not postulated for a generated congruence.
-/

namespace ImpDichotomy.Algebra

variable {D E : Type} {r : ℕ} {w : (Fin r → D) → D}

namespace OperationCongruence

def join (c d : OperationCongruence w) : OperationCongruence w := by
  let R : Set (D × D) := {p | ∃ z, c.setoid.r p.1 z ∧ d.setoid.r z p.2}
  have hR : CompatibleRelation w w R := by
    intro a b hab
    choose z hcz hdz using hab
    exact ⟨w z, c.compatible a z hcz, d.compatible z b hdz⟩
  have hdiag : ∀ a, (a, a) ∈ R := fun a => ⟨a, c.setoid.refl a, d.setoid.refl a⟩
  refine {
    setoid := {
      r := Relation.ReflTransGen (fun a b => (a, b) ∈ R)
      iseqv := ⟨fun _ => .refl, ?_, fun hab hbc => hab.trans hbc⟩
    }
    compatible := reflTransGen_compatible hR hdiag
  }
  intro a b hab
  induction hab with
  | refl => exact .refl
  | @tail b e hab hbe ih =>
      obtain ⟨z, hbz, hze⟩ := hbe
      have hez : (e, z) ∈ R := ⟨e, c.setoid.refl e, d.setoid.symm hze⟩
      have hzb : (z, b) ∈ R := ⟨b, c.setoid.symm hbz, d.setoid.refl b⟩
      exact ((Relation.ReflTransGen.single hez).tail hzb).trans ih

theorem le_join_left (c d : OperationCongruence w) : c ≤ c.join d := by
  intro a b hab
  exact .single ⟨b, hab, d.setoid.refl b⟩

theorem le_join_right (c d : OperationCongruence w) : d ≤ c.join d := by
  intro a b hab
  exact .single ⟨a, c.setoid.refl a, hab⟩

theorem join_le {c d e : OperationCongruence w} (hc : c ≤ e) (hd : d ≤ e) :
    c.join d ≤ e := by
  intro a b hab
  induction hab with
  | refl => exact e.setoid.refl a
  | tail hab hbc ih =>
      obtain ⟨z, hcz, hdz⟩ := hbc
      exact e.setoid.trans ih (e.setoid.trans (hc _ _ hcz) (hd _ _ hdz))

theorem join_preserves_saturated {c d : OperationCongruence w} {B : Set D}
    (hc : ∀ a ∈ B, ∀ b, c.setoid.r a b → b ∈ B)
    (hd : ∀ a ∈ B, ∀ b, d.setoid.r a b → b ∈ B) :
    ∀ a ∈ B, ∀ b, (c.join d).setoid.r a b → b ∈ B := by
  intro a ha b hab
  induction hab with
  | refl => exact ha
  | tail hab hbc ih =>
      obtain ⟨z, hcz, hdz⟩ := hbc
      exact hd _ (hc _ ih _ hcz) _ hdz

end OperationCongruence

noncomputable def OperationHom.descend
    {u : (Fin r → E) → E} (f : OperationHom w u)
    (c : OperationCongruence w) (hc : c ≤ f.kernelCongruence) :
    OperationHom c.quotientOperation u := by
  let g : Quotient c.setoid → E := Quotient.lift f (fun a b hab => hc a b hab)
  refine ⟨g, ?_⟩
  intro args
  change f (w (fun i => (args i).out)) = u (fun i => g (args i))
  rw [f.map_operation]
  exact congrArg u (funext (fun i => congrArg g (Quotient.out_eq (args i))))

@[simp] theorem OperationHom.descend_mk
    {u : (Fin r → E) → E} (f : OperationHom w u)
    (c : OperationCongruence w) (hc : c ≤ f.kernelCongruence) (a : D) :
    f.descend c hc (Quotient.mk c.setoid a) = f a := rfl

theorem OperationHom.descend_surjective
    {u : (Fin r → E) → E} (f : OperationHom w u)
    (c : OperationCongruence w) (hc : c ≤ f.kernelCongruence)
    (hf : Function.Surjective f) : Function.Surjective (f.descend c hc) := by
  intro e
  obtain ⟨a, ha⟩ := hf e
  exact ⟨Quotient.mk c.setoid a, ha⟩

noncomputable def OperationHom.factorOfKernel
    {F : Type} {u : (Fin r → E) → E} {v : (Fin r → F) → F}
    (f : OperationHom w u) (hf : Function.Surjective f) (g : OperationHom w v)
    (hker : f.kernelCongruence ≤ g.kernelCongruence) : OperationHom u v :=
  (g.descend f.kernelCongruence hker).comp
    (f.kernelQuotientHom.inverseOfBijective
      ⟨f.kernelQuotientHom_injective, f.kernelQuotientHom_surjective hf⟩)

@[simp] theorem OperationHom.factorOfKernel_apply
    {F : Type} {u : (Fin r → E) → E} {v : (Fin r → F) → F}
    (f : OperationHom w u) (hf : Function.Surjective f) (g : OperationHom w v)
    (hker : f.kernelCongruence ≤ g.kernelCongruence) (a : D) :
    f.factorOfKernel hf g hker (f a) = g a := by
  change g.descend f.kernelCongruence hker
    (f.kernelQuotientHom.inverseOfBijective _ (f a)) = g a
  rw [← f.kernelQuotientHom_mk a, OperationHom.inverseOfBijective_apply]
  rfl

theorem OperationHom.factorOfKernel_surjective
    {F : Type} {u : (Fin r → E) → E} {v : (Fin r → F) → F}
    (f : OperationHom w u) (hf : Function.Surjective f) (g : OperationHom w v)
    (hker : f.kernelCongruence ≤ g.kernelCongruence) (hg : Function.Surjective g) :
    Function.Surjective (f.factorOfKernel hf g hker) := by
  intro b
  obtain ⟨a, ha⟩ := hg b
  exact ⟨f a, (f.factorOfKernel_apply hf g hker a).trans ha⟩

end ImpDichotomy.Algebra
