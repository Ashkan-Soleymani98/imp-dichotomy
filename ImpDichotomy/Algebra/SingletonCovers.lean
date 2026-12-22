import ImpDichotomy.Algebra.Polymorphisms
import ImpDichotomy.Reduction.Core

/-! # Actual singleton Taylor covers, including empty relation tables -/

namespace ImpDichotomy

theorem hasTaylor_of_subsingleton {D : Type} [Subsingleton D] (Γ : Language D) : HasTaylor Γ := by
  refine ⟨1,by decide,projectionOperation 0,preserves_projection 0,?_,?_⟩
  · exact isIdempotent_projection 0
  · intro i
    exact ⟨fun _ => false,fun _ => true,rfl,rfl,fun _ _ => Subsingleton.elim _ _⟩

theorem isTaylorSubdomain_singleton {D : Type} [Fintype D] (Γ : Language D) (a : D) :
    IsTaylorSubdomain Γ {a} := by
  classical
  letI : Subsingleton ({a} : Finset D) := ⟨by
    intro b c
    apply Subtype.ext
    exact (Finset.mem_singleton.mp b.property).trans (Finset.mem_singleton.mp c.property).symm⟩
  exact ⟨⟨a,Finset.mem_singleton_self a⟩,hasTaylor_of_subsingleton _⟩

theorem covered_of_constant {D : Type} [Fintype D] (Γ : Language D) (e : endomorphisms Γ)
    (a : D) (he : ∀ b,e.val b=a) : Covered Γ e :=
  ⟨{a},isTaylorSubdomain_singleton Γ a,fun b => Finset.mem_singleton.mpr (he b)⟩

end ImpDichotomy
