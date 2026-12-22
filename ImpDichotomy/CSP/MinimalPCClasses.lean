import ImpDichotomy.CSP.PCFiberPresentations
import ImpDichotomy.CSP.PCHomFibers

/-!
# Minimal PC domains are actual intersections of all PC classes

This is the class-fixing step used in source 8.8.  Intersecting a minimal
nonempty PC domain with any actual PC-congruence class meeting it cannot
shrink the domain.  Its finite PC presentation supplies the converse:
the domain is exactly one class of the actual intersection congruence.
Surjective homomorphisms onto obstruction-free PC algebras are therefore
constant on such a domain.  No linked-reduction result is assumed.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} {k : ℕ} {w : (Fin k → D) → D}

theorem minimal_pc_related_in_every_pc_congruence {B : Set D}
    (hB : IsMinimalNonemptySubuniverseOf (IsPCSubuniverse w) B)
    (c : OperationCongruence w) (hc : IsPCCongruence c)
    {a b : D} (ha : a ∈ B) (hb : b ∈ B) : c.setoid.r a b := by
  let C := B ∩ {d | c.setoid.r a d}
  have hCne : C.Nonempty := ⟨a, ha, c.setoid.refl a⟩
  have hCpc : IsPCSubuniverse w C := IsPCSubuniverse.inter_class hB.2.1 c hc a
  have hCB : C = B := hB.2.2 C hCne Set.inter_subset_left hCpc
  exact (hCB.symm ▸ hb).2

def pcKernel (w : (Fin k → D) → D) : OperationCongruence w where
  setoid := {
    r := fun a b => ∀ c : OperationCongruence w, IsPCCongruence c → c.setoid.r a b
    iseqv := ⟨fun a c _ => c.setoid.refl a,
      fun hab c hc => c.setoid.symm (hab c hc),
      fun hab hbc c hc => c.setoid.trans (hab c hc) (hbc c hc)⟩
  }
  compatible := by
    intro a b hab c hc
    exact c.compatible a b (fun i => hab i c hc)

theorem IsPCSubuniverse.kernel_saturated {B : Set D} (hB : IsPCSubuniverse w B)
    {a b : D} (ha : a ∈ B) (hab : (pcKernel w).setoid.r a b) : b ∈ B := by
  obtain ⟨n, c, representative, hc, hmem⟩ := hB.exists_congruence_presentation
  exact (hmem b).mpr (fun i => (c i).setoid.trans ((hmem a).mp ha i) (hab (c i) (hc i)))

theorem minimal_pc_is_pcKernel_class {B : Set D}
    (hB : IsMinimalNonemptySubuniverseOf (IsPCSubuniverse w) B) {a : D} (ha : a ∈ B) :
    B = {b | (pcKernel w).setoid.r a b} := by
  ext b
  constructor
  · intro hb c hc
    exact minimal_pc_related_in_every_pc_congruence hB c hc ha hb
  · exact fun hab => hB.2.1.kernel_saturated ha hab

theorem minimal_pc_hom_constant
    {v : (Fin k → E) → E} (h : OperationHom w v) (hsurj : Function.Surjective h)
    (hw : IsSpecialWeakNearUnanimity w) (hpc : PolynomiallyComplete v)
    (hno : NoProperBinaryAbsorber v) (hnc : NoProperCenter v) {B : Set D}
    (hB : IsMinimalNonemptySubuniverseOf (IsPCSubuniverse w) B)
    {a b : D} (ha : a ∈ B) (hb : b ∈ B) : h a = h b :=
  minimal_pc_related_in_every_pc_congruence hB h.kernelCongruence
    (kernel_isPCCongruence h hsurj hw hpc hno hnc) ha hb

theorem minimal_pc_hom_image_singleton
    {v : (Fin k → E) → E} (h : OperationHom w v) (hsurj : Function.Surjective h)
    (hw : IsSpecialWeakNearUnanimity w) (hpc : PolynomiallyComplete v)
    (hno : NoProperBinaryAbsorber v) (hnc : NoProperCenter v) {B : Set D}
    (hB : IsMinimalNonemptySubuniverseOf (IsPCSubuniverse w) B) {a : D} (ha : a ∈ B) :
    h '' B = {h a} := by
  apply Set.Subset.antisymm
  · rintro e ⟨b, hb, rfl⟩
    exact minimal_pc_hom_constant h hsurj hw hpc hno hnc hB hb ha
  · rintro e rfl
    exact ⟨a, ha, rfl⟩

end ImpDichotomy.CSP.AlgebraicReductions
