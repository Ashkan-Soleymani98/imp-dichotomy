import ImpDichotomy.CSP.WNUClassification

/-!
# PC blocks and linear-kernel-stable subuniverses

These are the literal algebraic data in Zhuk, Section 6.1 (the paragraph
preceding the definition of one-of-four subuniverses). A PC subuniverse is
a finite intersection of classes of actual PC congruences. The linear
kernel below is the intersection of all congruences with an actual linear
quotient. Its assertion of being itself linear is a further structural
theorem, not an assumption built into the definition.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D : Type} {r : ℕ} {w : (Fin r → D) → D}

def IsPCCongruence (c : OperationCongruence w) : Prop :=
  PolynomiallyComplete c.quotientOperation ∧
    NoProperBinaryAbsorber c.quotientOperation ∧ NoProperCenter c.quotientOperation

/-- Finite intersections include the full subuniverse (zero factors) and
can have empty intersection. Every class has an actual representative. -/
inductive IsPCSubuniverse (w : (Fin r → D) → D) : Set D → Prop
  | univ : IsPCSubuniverse w Set.univ
  | inter_class {B : Set D} (hB : IsPCSubuniverse w B)
      (c : OperationCongruence w) (hc : IsPCCongruence c) (a : D) :
      IsPCSubuniverse w (B ∩ {b | c.setoid.r a b})

theorem congruence_class_closed (hid : IsIdempotent w) (c : OperationCongruence w)
    (a : D) : IsSubuniverse w {b | c.setoid.r a b} := by
  intro b hb
  have h := c.compatible (fun _ => a) b hb
  simpa only [hid a] using h

theorem IsPCSubuniverse.closed (hid : IsIdempotent w) {B : Set D}
    (hB : IsPCSubuniverse w B) : IsSubuniverse w B := by
  induction hB with
  | univ => exact isSubuniverse_univ w
  | inter_class hB c hc a ih => exact ih.inter (congruence_class_closed hid c a)

theorem IsPCSubuniverse.inter {B C : Set D}
    (hB : IsPCSubuniverse w B) (hC : IsPCSubuniverse w C) :
    IsPCSubuniverse w (B ∩ C) := by
  induction hC with
  | univ => simpa only [Set.inter_univ] using hB
  | inter_class hC c hc a ih =>
      simpa only [Set.inter_assoc] using IsPCSubuniverse.inter_class ih c hc a

theorem IsPCCongruence.class_isPCSubuniverse {c : OperationCongruence w}
    (hc : IsPCCongruence c) (a : D) : IsPCSubuniverse w {b | c.setoid.r a b} := by
  simpa only [Set.univ_inter] using IsPCSubuniverse.inter_class .univ c hc a

/-- Actual intersection, as a compatible equivalence relation. No claim
that its quotient is linear is assumed here. -/
def linearKernel (w : (Fin r → D) → D) : OperationCongruence w where
  setoid := {
    r := fun a b => ∀ c : OperationCongruence w,
      IsLinear c.quotientOperation → c.setoid.r a b
    iseqv := ⟨fun a c _ => c.setoid.refl a,
      fun hab c hc => c.setoid.symm (hab c hc),
      fun hab hbc c hc => c.setoid.trans (hab c hc) (hbc c hc)⟩
  }
  compatible := by
    intro a b hab c hc
    exact c.compatible a b (fun i => hab i c hc)

theorem linearKernel_le (c : OperationCongruence w) (hc : IsLinear c.quotientOperation) :
    linearKernel w ≤ c := fun _ _ hab => hab c hc

def IsLinearSubuniverse (w : (Fin r → D) → D) (B : Set D) : Prop :=
  IsSubuniverse w B ∧ ∀ a ∈ B, ∀ b, (linearKernel w).setoid.r a b → b ∈ B

theorem linear_class_isLinearSubuniverse (hid : IsIdempotent w)
    (c : OperationCongruence w) (hc : IsLinear c.quotientOperation) (a : D) :
    IsLinearSubuniverse w {b | c.setoid.r a b} :=
  ⟨congruence_class_closed hid c a,
    fun _ hab _ hbc => c.setoid.trans hab (linearKernel_le c hc _ _ hbc)⟩

theorem IsLinearSubuniverse.inter {B C : Set D}
    (hB : IsLinearSubuniverse w B) (hC : IsLinearSubuniverse w C) :
    IsLinearSubuniverse w (B ∩ C) :=
  ⟨hB.1.inter hC.1, fun a ha b hab => ⟨hB.2 a ha.1 b hab, hC.2 a ha.2 b hab⟩⟩

/-- Inclusion minimality always includes the actual nonempty witness;
properness relative to a reduction step is stated separately. -/
def IsMinimalNonemptySubuniverseOf (property : Set D → Prop) (B : Set D) : Prop :=
  B.Nonempty ∧ property B ∧
    ∀ C : Set D, C.Nonempty → C ⊆ B → property C → C = B

end ImpDichotomy.CSP.AlgebraicReductions
