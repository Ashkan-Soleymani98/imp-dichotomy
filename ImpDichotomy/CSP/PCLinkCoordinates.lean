import ImpDichotomy.CSP.PCLinkGadgets

/-!
# Actual quotient coordinate maps on the source8.8 gadget

Each of the four original-relation copies retains a right endpoint and
its independent internal tuple.  Their coordinate maps are proved to be
operation homomorphisms.  If the actual original coordinate/quotient
relation is full, the source first/last assignment patterns prove that
the corresponding map from the actual gadget solution algebra is onto.
Its prescribed class fiber is consequently an actual PC subuniverse.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions.PCLink

open Algebra Relations

variable {D Y : Type} {A : Y → Type} {k : ℕ}

def BodyCarrier (D : Type) (A : Y → Type) : Option Y → Type
  | none => D
  | some y => A y

instance bodyCarrierFinite [Finite D] [∀ y, Finite (A y)] (z : Option Y) :
    Finite (BodyCarrier D A z) := by
  cases z with
  | none => exact (inferInstance : Finite D)
  | some y => exact (inferInstance : Finite (A y))

def bodyOperations (w : (Fin k → D) → D) (v : ∀ y, (Fin k → A y) → A y) :
    ∀ z, (Fin k → BodyCarrier D A z) → BodyCarrier D A z
  | none => w
  | some y => v y

def bodyTuple (right : D) (internal : ∀ y, A y) : ∀ z, BodyCarrier D A z
  | none => right
  | some y => internal y

def projected (s : Assignment D (∀ y, A y)) (copy : Fin 4) : ∀ z, BodyCarrier D A z :=
  bodyTuple (if copy.val < 2 then s.1 1 else s.1 2) (s.2 copy)

theorem bodyTuple_operation (w : (Fin k → D) → D) (v : ∀ y, (Fin k → A y) → A y)
    (right : Fin k → D) (internal : Fin k → ∀ y, A y) (z : Option Y) :
    bodyTuple (w right) (Relations.productOperation v internal) z =
      bodyOperations w v z (fun q => bodyTuple (right q) (internal q) z) := by
  cases z <;> rfl

def coordinateHom (w : (Fin k → D) → D) (v : ∀ y, (Fin k → A y) → A y)
    (copy : Fin 4) (z : Option Y) :
    OperationHom (operation w (Relations.productOperation v)) (bodyOperations w v z) where
  toFun := fun s => projected s copy z
  map_operation := by
    intro s
    cases z with
    | none =>
        by_cases hc : copy.val < 2 <;>
          simp [projected, bodyTuple, bodyOperations, hc, operation, Algebra.productOperation, powerOperation]
    | some y => rfl

noncomputable def quotientCoordinateHom (w : (Fin k → D) → D) (v : ∀ y, (Fin k → A y) → A y)
    (copy : Fin 4) (z : Option Y) (c : OperationCongruence (bodyOperations w v z)) :
    OperationHom (operation w (Relations.productOperation v)) c.quotientOperation :=
  c.quotientHom.comp (coordinateHom w v copy z)

def bodySlice {w : (Fin k → D) → D} {v : ∀ y, (Fin k → A y) → A y}
    (R : D → D → (∀ y, A y) → Prop) (z : Option Y)
    (c : OperationCongruence (bodyOperations w v z)) : Set (D × Quotient c.setoid) :=
  {p | ∃ right internal, R p.1 right internal ∧ c.quotientHom (bodyTuple right internal z) = p.2}

theorem bodySlice_compatible {w : (Fin k → D) → D} {v : ∀ y, (Fin k → A y) → A y}
    {R : D → D → (∀ y, A y) → Prop}
    (hR : ∀ a b t, (∀ q, R (a q) (b q) (t q)) →
      R (w a) (w b) (Relations.productOperation v t))
    (z : Option Y) (c : OperationCongruence (bodyOperations w v z)) :
    CompatibleRelation w c.quotientOperation (bodySlice R z c) := by
  classical
  intro a q h
  choose b t ht heq using h
  refine ⟨w b, Relations.productOperation v t, hR a b t ht, ?_⟩
  change c.quotientHom (bodyTuple (w b) (Relations.productOperation v t) z) = c.quotientOperation q
  rw [bodyTuple_operation, c.quotientHom.map_operation]
  exact congrArg c.quotientOperation (funext heq)

theorem bodySlice_subdirect {w : (Fin k → D) → D} {v : ∀ y, (Fin k → A y) → A y}
    {R : D → D → (∀ y, A y) → Prop}
    (hleft : ∀ a, ∃ b t, R a b t) (z : Option Y)
    (hbody : ∀ d : BodyCarrier D A z, ∃ a b t, R a b t ∧ bodyTuple b t z = d)
    (c : OperationCongruence (bodyOperations w v z)) : Algebra.IsSubdirect (bodySlice R z c) := by
  constructor
  · intro a
    obtain ⟨b, t, ht⟩ := hleft a
    exact ⟨c.quotientHom (bodyTuple b t z), b, t, ht, rfl⟩
  · intro q
    obtain ⟨a, b, t, ht, heq⟩ := hbody q.out
    refine ⟨a, b, t, ht, ?_⟩
    rw [heq]
    exact Quotient.out_eq q

theorem firstPattern_projected (a b right : D) (t ab bb : ∀ y, A y) (copy : Fin 4)
    (hc : copy.val < 2) : projected (firstPattern a b right t ab bb) copy = bodyTuple right t := by
  fin_cases copy <;> simp_all [projected, firstPattern]

theorem lastPattern_projected (a b right : D) (t ab bb : ∀ y, A y) (copy : Fin 4)
    (hc : ¬ copy.val < 2) : projected (lastPattern a b right t ab bb) copy = bodyTuple right t := by
  fin_cases copy <;> simp_all [projected, lastPattern]

theorem quotient_map_surjective_of_full
    {w : (Fin k → D) → D} {v : ∀ y, (Fin k → A y) → A y}
    (hw : IsIdempotent w) {B : Set D} (hB : IsSubuniverse w B)
    {R : D → D → (∀ y, A y) → Prop}
    (hR : ∀ a b t, (∀ q, R (a q) (b q) (t q)) → R (w a) (w b) (Relations.productOperation v t))
    {a b : D} (ha : a ∈ B) (hb : b ∈ B) {ab bb : ∀ y, A y}
    (hab : R a b ab) (hbb : R b b bb) (copy : Fin 4) (z : Option Y)
    (c : OperationCongruence (bodyOperations w v z)) (hfull : bodySlice R z c = Set.univ) :
    Function.Surjective ((quotientCoordinateHom w v copy z c).comp (inclusionHom (closed hw hB hR a b))) := by
  intro q
  by_cases hc : copy.val < 2
  · have hq : (a, q) ∈ bodySlice R z c := hfull.symm ▸ Set.mem_univ _
    obtain ⟨right, t, ht, heq⟩ := hq
    refine ⟨⟨firstPattern a b right t ab bb, firstPattern_mem ha ht hab hbb⟩, ?_⟩
    change c.quotientHom (projected (firstPattern a b right t ab bb) copy z) = q
    rw [firstPattern_projected a b right t ab bb copy hc]
    exact heq
  · have hq : (b, q) ∈ bodySlice R z c := hfull.symm ▸ Set.mem_univ _
    obtain ⟨right, t, ht, heq⟩ := hq
    refine ⟨⟨lastPattern a b right t ab bb, lastPattern_mem hb ht hab hbb⟩, ?_⟩
    change c.quotientHom (projected (lastPattern a b right t ab bb) copy z) = q
    rw [lastPattern_projected a b right t ab bb copy hc]
    exact heq

theorem full_type_fiber_isPC
    {w : (Fin k → D) → D} {v : ∀ y, (Fin k → A y) → A y}
    (hw : IsSpecialWeakNearUnanimity w) (hv : ∀ y, IsSpecialWeakNearUnanimity (v y))
    {B : Set D} (hB : IsSubuniverse w B) {R : D → D → (∀ y, A y) → Prop}
    (hR : ∀ a b t, (∀ q, R (a q) (b q) (t q)) → R (w a) (w b) (Relations.productOperation v t))
    {a b : D} (ha : a ∈ B) (hb : b ∈ B) {ab bb : ∀ y, A y}
    (hab : R a b ab) (hbb : R b b bb) (copy : Fin 4) (z : Option Y)
    (c : OperationCongruence (bodyOperations w v z)) (hc : IsPCCongruence c)
    (hfull : bodySlice R z c = Set.univ) (value : Quotient c.setoid) :
    IsPCSubuniverse (restrictedOperation (closed hw.1.1 hB hR a b))
      {s : gadget R B a b | c.quotientHom (projected s.val copy z) = value} := by
  let f := (quotientCoordinateHom w v copy z c).comp (inclusionHom (closed hw.1.1 hB hR a b))
  have hsurj : Function.Surjective f := quotient_map_surjective_of_full hw.1.1 hB hR ha hb hab hbb copy z c hfull
  exact hom_fiber_isPCSubuniverse f hsurj
    (restrictedOperation_isSpecialWeakNearUnanimity _ (operation_special hw (productOperation_special v hv)))
    hc.1 hc.2.1 hc.2.2 value

end ImpDichotomy.CSP.AlgebraicReductions.PCLink
