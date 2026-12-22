import ImpDichotomy.CSP.PCLinkCoordinates

/-!
# Both source8.8 class types give actual PC fibers on the gadget

For a full original coordinate/quotient relation, the explicit onto
patterns give the already proved PC fiber.  For a proper relation, its
actual homomorphism is constant on the minimal reduced endpoint domain.
Every one of the four gadget copies has its left endpoint in that domain,
so its prescribed class fiber is the whole gadget solution algebra.
No class-type or fiber-correctness principle is supplied.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions.PCLink

open Algebra Relations

variable {D Y : Type} {A : Y → Type} {k : ℕ}

def copyLeft (a b : D) (s : Assignment D (∀ y, A y)) (copy : Fin 4) : D :=
  ![a, s.1 0, s.1 0, b] copy

def copyRight (s : Assignment D (∀ y, A y)) (copy : Fin 4) : D :=
  if copy.val < 2 then s.1 1 else s.1 2

theorem copyLeft_mem {B : Set D} {R : D → D → (∀ y, A y) → Prop}
    {a b : D} (ha : a ∈ B) (hb : b ∈ B) {s : Assignment D (∀ y, A y)}
    (hs : s ∈ gadget R B a b) (copy : Fin 4) : copyLeft a b s copy ∈ B := by
  fin_cases copy
  · exact ha
  · exact hs.1
  · exact hs.1
  · exact hb

theorem copy_mem_relation {B : Set D} {R : D → D → (∀ y, A y) → Prop}
    {a b : D} {s : Assignment D (∀ y, A y)} (hs : s ∈ gadget R B a b) (copy : Fin 4) :
    R (copyLeft a b s copy) (copyRight s copy) (s.2 copy) := by
  fin_cases copy
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2.1
  · exact hs.2.2.2.2

theorem nonfull_type_constant [Finite D] [∀ y, Finite (A y)]
    {w : (Fin k → D) → D} {v : ∀ y, (Fin k → A y) → A y}
    (hw : IsSpecialWeakNearUnanimity w) (hv : ∀ y, IsSpecialWeakNearUnanimity (v y))
    (hnc : NoProperCenter w) {B : Set D}
    (hB : IsMinimalNonemptySubuniverseOf (IsPCSubuniverse w) B)
    {R : D → D → (∀ y, A y) → Prop}
    (hR : ∀ a b t, (∀ q, R (a q) (b q) (t q)) → R (w a) (w b) (Relations.productOperation v t))
    (hleft : ∀ a, ∃ b t, R a b t) (z : Option Y)
    (hbody : ∀ d : BodyCarrier D A z, ∃ a b t, R a b t ∧ bodyTuple b t z = d)
    (c : OperationCongruence (bodyOperations w v z)) (hc : IsPCCongruence c)
    (hproper : bodySlice R z c ≠ Set.univ)
    {a b : D} (ha : a ∈ B) (hb : b ∈ B) {aa : ∀ y, A y} (haa : R a a aa)
    {s : Assignment D (∀ y, A y)} (hs : s ∈ gadget R B a b) (copy : Fin 4) :
    c.quotientHom (projected s copy z) = c.quotientHom (bodyTuple a aa z) := by
  classical
  letI : Fintype (Quotient c.setoid) := Fintype.ofFinite _
  have hvz : IsSpecialWeakNearUnanimity (bodyOperations w v z) := by
    cases z with
    | none => exact hw
    | some y => exact hv y
  obtain ⟨value, hvalue⟩ := (pc_binary_minimal_domain_dichotomy hw
    (c.quotientOperation_isSpecialWeakNearUnanimity hvz) hc.1 hc.2.1 hc.2.2 hnc
    (bodySlice_compatible hR z c) (bodySlice_subdirect hleft z hbody c) hB).resolve_left hproper
  have hbase : c.quotientHom (bodyTuple a aa z) = value :=
    (hvalue a ha _).mp ⟨a, aa, haa, rfl⟩
  have hsvalue : c.quotientHom (projected s copy z) = value := by
    apply (hvalue (copyLeft a b s copy) (copyLeft_mem ha hb hs copy) _).mp
    exact ⟨copyRight s copy, s.2 copy, copy_mem_relation hs copy, rfl⟩
  exact hsvalue.trans hbase.symm

theorem every_class_fiber_isPC [Finite D] [∀ y, Finite (A y)]
    {w : (Fin k → D) → D} {v : ∀ y, (Fin k → A y) → A y}
    (hw : IsSpecialWeakNearUnanimity w) (hv : ∀ y, IsSpecialWeakNearUnanimity (v y))
    (hnc : NoProperCenter w) {B : Set D}
    (hB : IsMinimalNonemptySubuniverseOf (IsPCSubuniverse w) B)
    {R : D → D → (∀ y, A y) → Prop}
    (hR : ∀ a b t, (∀ q, R (a q) (b q) (t q)) → R (w a) (w b) (Relations.productOperation v t))
    (hleft : ∀ a, ∃ b t, R a b t) (z : Option Y)
    (hbody : ∀ d : BodyCarrier D A z, ∃ a b t, R a b t ∧ bodyTuple b t z = d)
    {a b : D} (ha : a ∈ B) (hb : b ∈ B) {aa ab bb : ∀ y, A y}
    (haa : R a a aa) (hab : R a b ab) (hbb : R b b bb) (copy : Fin 4)
    (c : OperationCongruence (bodyOperations w v z)) (hc : IsPCCongruence c) :
    IsPCSubuniverse (restrictedOperation (closed hw.1.1 (hB.2.1.closed hw.1.1) hR a b))
      {s : gadget R B a b | c.quotientHom (projected s.val copy z) = c.quotientHom (bodyTuple a aa z)} := by
  classical
  by_cases hfull : bodySlice R z c = Set.univ
  · exact full_type_fiber_isPC hw hv (hB.2.1.closed hw.1.1) hR ha hb hab hbb copy z c hc hfull _
  · have heq : {s : gadget R B a b |
        c.quotientHom (projected s.val copy z) = c.quotientHom (bodyTuple a aa z)} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro s
      exact nonfull_type_constant hw hv hnc hB hR hleft z hbody c hc hfull ha hb haa s.property copy
    rw [heq]
    exact .univ

end ImpDichotomy.CSP.AlgebraicReductions.PCLink
