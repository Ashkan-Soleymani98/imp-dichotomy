import ImpDichotomy.CSP.PCFiberPresentations

/-!
# Simultaneous actual PC-congruence coordinates

A finite PC presentation at each original coordinate is flattened to the
sigma index of its actual congruences. The tuple map sends an original
coordinate to each of its quotient classes. Its image of a compatible
subdirect relation is compatible and subdirect, and simultaneous PC
restriction is exactly equality to the explicit tuple of class values.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} {A : I → Type} {r : ℕ}

structure PCFamilyPresentation (w : ∀ i, (Fin r → A i) → A i) (C : ∀ i, Set (A i)) where
  count : I → ℕ
  congruence : (i : I) → Fin (count i) → OperationCongruence (w i)
  representative : (i : I) → Fin (count i) → A i
  pc : ∀ i j, IsPCCongruence (congruence i j)
  mem_iff : ∀ i a, a ∈ C i ↔ ∀ j, (congruence i j).setoid.r (representative i j) a

noncomputable def PCFamilyPresentation.ofSubuniverses
    (w : ∀ i, (Fin r → A i) → A i) (C : ∀ i, Set (A i))
    (hC : ∀ i, IsPCSubuniverse (w i) (C i)) : PCFamilyPresentation w C := by
  classical
  choose n c a hc hmem using fun i => (hC i).exists_congruence_presentation
  exact ⟨n, c, a, hc, hmem⟩

namespace PCFamilyPresentation

variable {w : ∀ i, (Fin r → A i) → A i} {C : ∀ i, Set (A i)} (P : PCFamilyPresentation w C)

abbrev Index := (i : I) × Fin (P.count i)

abbrev Carrier (q : P.Index) := Quotient (P.congruence q.1 q.2).setoid

noncomputable instance [∀ i, Fintype (A i)] (q : P.Index) : Fintype (P.Carrier q) := Fintype.ofFinite _

noncomputable def operation (q : P.Index) : (Fin r → P.Carrier q) → P.Carrier q :=
  (P.congruence q.1 q.2).quotientOperation

noncomputable def tupleHom : OperationHom (Relations.productOperation w)
    (Relations.productOperation P.operation) where
  toFun row q := Quotient.mk (P.congruence q.1 q.2).setoid (row q.1)
  map_operation row := funext (fun q =>
    ((P.congruence q.1 q.2).quotientOperation_mk (fun i => row i q.1)).symm)

def value : (q : P.Index) → P.Carrier q :=
  fun q => Quotient.mk (P.congruence q.1 q.2).setoid (P.representative q.1 q.2)

theorem mem_iff_quotients (i : I) (a : A i) :
    a ∈ C i ↔ ∀ j, Quotient.mk (P.congruence i j).setoid a = P.value ⟨i, j⟩ := by
  constructor
  · intro ha j
    exact Quotient.sound ((P.congruence i j).setoid.symm ((P.mem_iff i a).mp ha j))
  · intro ha
    apply (P.mem_iff i a).mpr
    intro j
    exact (P.congruence i j).setoid.symm (Quotient.exact (ha j))

theorem all_mem_iff (row : ∀ i, A i) :
    (∀ i, row i ∈ C i) ↔ P.tupleHom row = P.value := by
  constructor
  · intro hrow
    funext q
    exact (P.mem_iff_quotients q.1 (row q.1)).mp (hrow q.1) q.2
  · intro heq i
    exact (P.mem_iff_quotients i (row i)).mpr (fun j => congrFun heq ⟨i, j⟩)

def imageRelation (R : Set (∀ i, A i)) : Set ((q : P.Index) → P.Carrier q) := P.tupleHom '' R

theorem imageRelation_closed {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation w) R) :
    IsSubuniverse (Relations.productOperation P.operation) (P.imageRelation R) :=
  P.tupleHom.image_isSubuniverse hR

theorem imageRelation_subdirect {R : Set (∀ i, A i)} (hR : IsSubdirectRelation R) :
    IsSubdirectRelation (P.imageRelation R) := by
  intro q a
  obtain ⟨row, hrow, hcoord⟩ := hR q.1 a.out
  refine ⟨P.tupleHom row, ⟨row, hrow, rfl⟩, ?_⟩
  change Quotient.mk (P.congruence q.1 q.2).setoid (row q.1) = a
  rw [hcoord]
  exact Quotient.out_eq a

theorem special (hw : ∀ i, IsSpecialWeakNearUnanimity (w i)) (q : P.Index) :
    IsSpecialWeakNearUnanimity (P.operation q) :=
  (P.congruence q.1 q.2).quotientOperation_isSpecialWeakNearUnanimity (hw q.1)

theorem no_binary (q : P.Index) : NoProperBinaryAbsorber (P.operation q) := (P.pc q.1 q.2).2.1
theorem no_center (q : P.Index) : NoProperCenter (P.operation q) := (P.pc q.1 q.2).2.2
theorem polynomiallyComplete (q : P.Index) : PolynomiallyComplete (P.operation q) := (P.pc q.1 q.2).1

end PCFamilyPresentation

end ImpDichotomy.CSP.AlgebraicReductions
