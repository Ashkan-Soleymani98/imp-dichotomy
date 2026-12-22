import ImpDichotomy.CSP.RetractedBridges
import ImpDichotomy.Algebra.SpecialWeakNearUnanimity

/-!
# Lifting actual retract terms back to original unary polynomials

Every term of the operation `h ∘ w` becomes an actual unary polynomial
of the original operation when its inputs do.  In particular, the
pointed maps of any derived special-WNU term, composed with `h`, are
idempotent original unary polynomials with image inside `range h`.
Minimum-range retracts therefore force such an image to be all of
`range h` as soon as it retains the specified off-diagonal difference.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D Y : Type} {k r : ℕ} {w : (Fin k → D) → D} {h : D → D}

theorem isUnaryPolynomial_node (f : Fin k → D → D)
    (hf : ∀ j, IsUnaryPolynomial w (f j)) :
    IsUnaryPolynomial w (fun a => w (fun j => f j a)) := by
  classical
  choose terms heval using hf
  refine ⟨.node terms, ?_⟩
  intro a
  exact congrArg w (funext (fun j => heval j a))

def retractLift (h : D → D) (a : D) : Set.range h := ⟨h a, ⟨a, rfl⟩⟩

theorem retractTerm_unaryPolynomial (hpoly : IsUnaryPolynomial w h)
    (term : AlgebraTerm k Y) (a : Y → D → Set.range h)
    (ha : ∀ y, IsUnaryPolynomial w (fun x => (a y x).val)) :
    IsUnaryPolynomial w (fun x => (term.eval (polynomialRetractOperation w h)
      (fun y => a y x)).val) := by
  induction term with
  | var y => exact ha y
  | node children ih =>
    exact hpoly.comp (isUnaryPolynomial_node
      (fun j x => ((children j).eval (polynomialRetractOperation w h) (fun y => a y x)).val) ih)

/-- The unary map appearing in the minimal-retract step is an actual
original polynomial, even if the special operation has a different arity. -/
theorem retractTerm_pointed_polynomial (hpoly : IsUnaryPolynomial w h)
    (term : AlgebraTerm k (Fin r)) (i : Fin r) (base : Set.range h) :
    IsUnaryPolynomial w (fun x =>
      (pointed (term.eval (polynomialRetractOperation w h)) i base (retractLift h x)).val) := by
  apply retractTerm_unaryPolynomial hpoly term
  intro j
  by_cases hj : j = i
  · simpa only [oneException, if_pos hj] using hpoly
  · simpa only [oneException, if_neg hj] using isUnaryPolynomial_constant w base.val

def liftedRetractPointed (h : D → D) (t : (Fin r → Set.range h) → Set.range h)
    (i : Fin r) (base : Set.range h) : D → D :=
  fun x => (pointed t i base (retractLift h x)).val

theorem liftedRetractPointed_idempotent (hid : ∀ a, h (h a) = h a)
    {t : (Fin r → Set.range h) → Set.range h} (ht : IsSpecialWeakNearUnanimity t)
    (i : Fin r) (base : Set.range h) :
    ∀ a, liftedRetractPointed h t i base (liftedRetractPointed h t i base a) =
      liftedRetractPointed h t i base a := by
  intro a
  have hfix : retractLift h (pointed t i base (retractLift h a)).val =
      pointed t i base (retractLift h a) :=
    Subtype.ext (fixed_of_mem_range hid (pointed t i base (retractLift h a)).property)
  change (pointed t i base (retractLift h (pointed t i base (retractLift h a)).val)).val = _
  rw [hfix, ht.2 i base (retractLift h a)]
  rfl

theorem liftedRetractPointed_range_subset (t : (Fin r → Set.range h) → Set.range h)
    (i : Fin r) (base : Set.range h) :
    Set.range (liftedRetractPointed h t i base) ⊆ Set.range h := by
  rintro _ ⟨a, rfl⟩
  exact (pointed t i base (retractLift h a)).property

/-- A special WNU is actually derived on the retract, and all of its
lifted pointed maps are certified original idempotent unary polynomials. -/
theorem exists_special_retract_with_polynomial_pointed [Finite D]
    (hk : 3 ≤ k) (hw : IsWeakNearUnanimity w)
    (hpoly : IsUnaryPolynomial w h) (hid : ∀ a, h (h a) = h a) :
    ∃ r : ℕ, 3 ≤ r ∧ ∃ term : AlgebraTerm k (Fin r),
      IsSpecialWeakNearUnanimity (term.eval (polynomialRetractOperation w h)) ∧
      ∀ i : Fin r, ∀ base : Set.range h,
        IsUnaryPolynomial w
          (liftedRetractPointed h (term.eval (polynomialRetractOperation w h)) i base) ∧
        (∀ a, liftedRetractPointed h (term.eval (polynomialRetractOperation w h)) i base
          (liftedRetractPointed h (term.eval (polynomialRetractOperation w h)) i base a) =
            liftedRetractPointed h (term.eval (polynomialRetractOperation w h)) i base a) ∧
        Set.range (liftedRetractPointed h (term.eval (polynomialRetractOperation w h)) i base) ⊆
          Set.range h := by
  classical
  letI : Fintype (Set.range h) := Fintype.ofFinite _
  obtain ⟨r, hr, term, ht⟩ := weakNearUnanimity_exists_special_term hk
    (polynomialRetractOperation_wnu hid hw)
  exact ⟨r, hr, term, ht, fun i base => ⟨retractTerm_pointed_polynomial hpoly term i base,
    liftedRetractPointed_idempotent hid ht i base, liftedRetractPointed_range_subset _ i base⟩⟩

/-- The exact minimality consequence, with retention of the relation
difference kept as the remaining local mathematical obligation. -/
theorem minimal_retract_pointed_range_eq [Finite D]
    {σ δ : Set (D × D)} (hpoly : IsUnaryPolynomial w h) (hid : ∀ a, h (h a) = h a)
    (hmin : ∀ g : D → D, IsUnaryPolynomial w g → (∀ a, g (g a) = g a) →
      CarriesDifference σ δ g → (Set.range h).ncard ≤ (Set.range g).ncard)
    (term : AlgebraTerm k (Fin r))
    (ht : IsSpecialWeakNearUnanimity (term.eval (polynomialRetractOperation w h)))
    (i : Fin r) (base : Set.range h)
    (hdiff : CarriesDifference σ δ
      (liftedRetractPointed h (term.eval (polynomialRetractOperation w h)) i base)) :
    Set.range (liftedRetractPointed h (term.eval (polynomialRetractOperation w h)) i base) =
      Set.range h :=
  minimal_polynomial_retract_range_eq hmin (retractTerm_pointed_polynomial hpoly term i base)
    (liftedRetractPointed_idempotent hid ht i base) hdiff
    (liftedRetractPointed_range_subset _ i base)

/-- A surjective idempotent pointed map on the actual retract is the identity. -/
theorem pointed_eq_of_lifted_range_eq
    {t : (Fin r → Set.range h) → Set.range h} (ht : IsSpecialWeakNearUnanimity t)
    (i : Fin r) (base : Set.range h)
    (hfull : Set.range (liftedRetractPointed h t i base) = Set.range h)
    (a : Set.range h) : pointed t i base a = a := by
  have hsurj : Function.Surjective (pointed t i base) := by
    intro b
    have hmem : b.val ∈ Set.range (liftedRetractPointed h t i base) := hfull.symm ▸ b.property
    obtain ⟨x, hx⟩ := hmem
    exact ⟨retractLift h x, Subtype.ext hx⟩
  obtain ⟨b, hb⟩ := hsurj a
  rw [← hb]
  exact ht.2 i base b

/-- The minimal polynomial retract forces a pointed identity as soon as
that actual map is shown to retain the specified relation difference. -/
theorem minimal_retract_pointed_eq [Finite D]
    {σ δ : Set (D × D)} (hpoly : IsUnaryPolynomial w h) (hid : ∀ a, h (h a) = h a)
    (hmin : ∀ g : D → D, IsUnaryPolynomial w g → (∀ a, g (g a) = g a) →
      CarriesDifference σ δ g → (Set.range h).ncard ≤ (Set.range g).ncard)
    (term : AlgebraTerm k (Fin r))
    (ht : IsSpecialWeakNearUnanimity (term.eval (polynomialRetractOperation w h)))
    (i : Fin r) (base : Set.range h)
    (hdiff : CarriesDifference σ δ
      (liftedRetractPointed h (term.eval (polynomialRetractOperation w h)) i base))
    (a : Set.range h) :
    pointed (term.eval (polynomialRetractOperation w h)) i base a = a :=
  pointed_eq_of_lifted_range_eq ht i base
    (minimal_retract_pointed_range_eq hpoly hid hmin term ht i base hdiff) a

end ImpDichotomy.CSP.Relations
