import ImpDichotomy.CSP.AllWeakerEmbeddings

/-! # Actual local assignment images of supported global constraints -/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Algebra

variable {I X : Type} [Fintype I] {A : X→Type} {r : ℕ}

def localPredicateImage (parent : I→X) (d : Constraint X A) : Constraint I (fun i => A (parent i)) where
  Index := I
  enumeration := inferInstance
  scope := id
  relation := restrictAssignment parent '' d.predicate

theorem localPredicateImage_compatible (parent : I→X) (d : Constraint X A)
    (w : ∀x,(Fin r→A x)→A x) (hd : d.Compatible w) :
    (localPredicateImage parent d).Compatible (fun i => w (parent i)) :=
  (restrictAssignmentHom parent w).image_isSubuniverse (predicate_closed hd)

theorem localPredicateImage_preimage (parent : I→X) (d : Constraint X A)
    (hscope : ∀j,∃i,parent i=d.scope j) :
    (restrictAssignment parent) ⁻¹' (localPredicateImage parent d).predicate=d.predicate := by
  ext a
  constructor
  · rintro ⟨b,hb,hba⟩
    apply (d.satisfies_congr_on_scope (a := b) (b := a) ?_).mp hb
    intro j
    obtain ⟨i,hi⟩ := hscope j
    rw [←hi]
    exact congrFun hba i
  · intro ha
    exact ⟨a,ha,rfl⟩

theorem localPredicateImage_weaker [∀x,Nonempty (A x)]
    (parent : I→X) (hinj : Function.Injective parent)
    (c : Constraint I (fun i => A (parent i))) (hfull : Function.Surjective c.scope)
    (d : Constraint X A) (hweak : d.WeakerOrEquivalent (c.pushForward parent)) :
    (localPredicateImage parent d).WeakerOrEquivalent c := by
  refine ⟨fun i _ => hfull i,?_⟩
  intro b hb
  obtain ⟨a,ha⟩ := restrictAssignment_surjective parent hinj b
  have hc : (c.pushForward parent).Satisfies a := by
    change c.Satisfies (restrictAssignment parent a)
    rwa [ha]
  exact ⟨a,hweak.2 hc,ha⟩

end ImpDichotomy.CSP.Heterogeneous.Constraint
