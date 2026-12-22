import ImpDichotomy.Algebra.WNUTransport

/-! # Actual image algebras and relations defined by pairs of homomorphisms -/

namespace ImpDichotomy.Algebra

variable {H D E : Type} {r : ℕ} {v : (Fin r → H) → H}
    {w : (Fin r → D) → D} {u : (Fin r → E) → E}

def OperationHom.imageOperation (f : OperationHom v w) :=
  restrictedOperation (f.image_isSubuniverse (isSubuniverse_univ v))

def OperationHom.imageHom (f : OperationHom v w) : OperationHom v f.imageOperation where
  toFun a := ⟨f a, a, Set.mem_univ _, rfl⟩
  map_operation := fun _ => Subtype.ext (f.map_operation _)

theorem OperationHom.imageHom_surjective (f : OperationHom v w) :
    Function.Surjective f.imageHom := by
  intro d
  obtain ⟨a, _, had⟩ := d.property
  exact ⟨a, Subtype.ext had⟩

def homSpanRelation (f : OperationHom v w) (g : OperationHom v u) : Set (D × E) :=
  {p | ∃ h, f h = p.1 ∧ g h = p.2}

theorem homSpanRelation_compatible (f : OperationHom v w) (g : OperationHom v u) :
    CompatibleRelation w u (homSpanRelation f g) := by
  intro a b hab
  choose h hfa hgb using hab
  refine ⟨v h, ?_, ?_⟩
  · rw [f.map_operation]
    exact congrArg w (funext hfa)
  · rw [g.map_operation]
    exact congrArg u (funext hgb)

theorem homSpanRelation_subdirect (f : OperationHom v w) (g : OperationHom v u)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsSubdirect (homSpanRelation f g) := by
  constructor
  · intro d
    obtain ⟨h, hh⟩ := hf d
    exact ⟨g h, h, hh, rfl⟩
  · intro e
    obtain ⟨h, hh⟩ := hg e
    exact ⟨f h, h, rfl, hh⟩

end ImpDichotomy.Algebra
