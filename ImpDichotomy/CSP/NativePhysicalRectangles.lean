import ImpDichotomy.CSP.NativePhysicalTupleEquivalences
import ImpDichotomy.CSP.RectangularForks

/-!
# Coordinate rectangles survive the actual native physical tuple map

The exact dependent tuple equivalence for an injective native scope maps
coordinate forks and their one-coordinate rectangle law. This concerns
the actual typed physical relation, including empty scopes and carriers.
-/

namespace ImpDichotomy.CSP.Relations

variable {I J : Type} {A : I → Type} {B : J → Type} [DecidableEq I] [DecidableEq J]

theorem coordinateFork_image_piCongr_iff
    (e : I≃J) (φ : ∀ i,A i≃B (e i)) (R : Set (∀ i,A i)) (i : I) (a b : A i) :
    (φ i a,φ i b)∈coordinateFork ((e.piCongr φ) '' R) (e i) ↔ (a,b)∈coordinateFork R i := by
  constructor
  · rintro ⟨c,⟨c0,hc0,rfl⟩,hca,hcb⟩
    refine ⟨c0,hc0,?_,?_⟩
    · exact (φ i).injective (by simpa only [Equiv.piCongr_apply_apply] using hca)
    · obtain ⟨d,hd,hdeq⟩ := hcb
      have hupd : e.piCongr φ (Function.update c0 i b)=
          Function.update (e.piCongr φ c0) (e i) (φ i b) := piCongr_update e φ c0 i b
      have heq : d=Function.update c0 i b := (e.piCongr φ).injective (hdeq.trans hupd.symm)
      exact heq ▸ hd
  · rintro ⟨c,hc,hca,hcb⟩
    refine ⟨e.piCongr φ c,⟨c,hc,rfl⟩,?_,?_⟩
    · simpa only [Equiv.piCongr_apply_apply,hca]
    · rw [←piCongr_update e φ c i b]
      exact ⟨_,hcb,rfl⟩

theorem IsRectangular.image_piCongr
    (e : I≃J) (φ : ∀ i,A i≃B (e i)) {R : Set (∀ i,A i)} (hR : IsRectangular R) :
    IsRectangular ((e.piCongr φ) '' R) := by
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rintro a ⟨a0,ha0,rfl⟩ b hab
  let b0 := (φ i).symm b
  have hb0 : φ i b0=b := (φ i).apply_symm_apply b
  have hfork : (a0 i,b0)∈coordinateFork R i :=
    (coordinateFork_image_piCongr_iff e φ R i (a0 i) b0).mp (by
      simpa only [Equiv.piCongr_apply_apply,hb0] using hab)
  have hmem := hR i a0 ha0 b0 hfork
  have hupd := piCongr_update e φ a0 i b0
  rw [hb0] at hupd
  rw [←hupd]
  exact ⟨_,hmem,rfl⟩

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Relations

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
  {A : X → Finset D}

theorem rectangular_typedPhysicalRelation
    (c : Constraint X (fun x => (A x : Set D))) [DecidableEq c.Index]
    (hinj : Function.Injective c.scope) (hrect : IsRectangular c.relation) :
    IsRectangular c.typedPhysicalRelation := by
  rw [←c.physicalTupleEquiv_image_relation hinj]
  exact hrect.image_piCongr (c.physicalCoordinateEquiv hinj) (fun _ => Equiv.refl _)

end ImpDichotomy.CSP.Heterogeneous.Constraint
