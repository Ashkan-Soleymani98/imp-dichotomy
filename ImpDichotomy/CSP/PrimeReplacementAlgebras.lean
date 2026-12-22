import ImpDichotomy.CSP.PrimeReplacementSystems

/-!
# Algebraic correctness of the actual prime constraint replacement

The replacement retains all original coordinate operations and gives the
fresh variable the actual prime sum operation.  Preservation is proved
for the concrete selected relation and every unchanged constraint.  A
full-diagonal fork bridge therefore constructs an actual extended system
whose zero-section solutions equal the original solutions.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X K : Type} {A : X → Type} {m k : ℕ}

def Constraint.PreservedBy (c : Constraint X A) (w : ∀ x, (Fin k → A x) → A x) : Prop :=
  IsSubuniverse (Relations.productOperation (fun i => w (c.scope i))) c.relation

def System.PreservedBy (P : System X A m) (w : ∀ x, (Fin k → A x) → A x) : Prop :=
  ∀ j, (P.constraint j).PreservedBy w

def extendedOperations (w : ∀ x, (Fin k → A x) → A x) (u : (Fin k → K) → K) :
    ∀ x, (Fin k → ExtendedCarrier A K x) → ExtendedCarrier A K x :=
  fun x => match x with | .inl y => w y | .inr _ => u

theorem System.solutions_closed {P : System X A m}
    {w : ∀ x, (Fin k → A x) → A x} (hP : P.PreservedBy w) :
    IsSubuniverse (Relations.productOperation w) P.Solutions := by
  intro a ha j
  exact hP j (fun q i => a q ((P.constraint j).scope i)) (fun q => ha q j)

theorem liftConstraint_preserved (c : Constraint X A)
    {w : ∀ x, (Fin k → A x) → A x} (hc : c.PreservedBy w) (u : (Fin k → K) → K) :
    (liftConstraint c).PreservedBy (extendedOperations w u) := hc

theorem extendedConstraint_preserved (c : Constraint X A)
    {w : ∀ x, (Fin k → A x) → A x} {u : (Fin k → K) → K}
    {ζ : Set ((∀ i, A (c.scope i)) × K)}
    (hζ : CompatibleRelation (Relations.productOperation (fun i => w (c.scope i))) u ζ) :
    (extendedConstraint c ζ).PreservedBy (extendedOperations w u) := by
  intro a ha
  exact hζ (fun q i => a q (.inl i)) (fun q => a q (.inr ())) ha

theorem primeReplacement_preserved {P : System X A m} (selected : Fin m)
    {w : ∀ x, (Fin k → A x) → A x} {u : (Fin k → K) → K} (hP : P.PreservedBy w)
    {ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K)}
    (hζ : CompatibleRelation
      (Relations.productOperation (fun i => w ((P.constraint selected).scope i))) u ζ) :
    (primeReplacement P selected ζ).PreservedBy (extendedOperations w u) := by
  intro j
  by_cases hj : j = selected
  · subst j
    rw [primeReplacement_selected]
    exact extendedConstraint_preserved _ hζ
  · rw [primeReplacement_other P selected j hj]
    exact liftConstraint_preserved _ (hP j) u

/-- The actual local replacement furnished by the proved prime bridge theorem.
The remaining global input is a full-diagonal bridge, not a supplied prime
extension, linear equation, or solver principle. -/
theorem exists_primeReplacement
    (P : System X A m) (selected : Fin m)
    (w : ∀ x, (Fin k → A x) → A x) (hP : P.PreservedBy w)
    [DecidableEq (P.constraint selected).Index]
    (hcritical : Relations.IsCritical (fun i => w ((P.constraint selected).scope i))
      (P.constraint selected).relation)
    (hsub : Relations.IsSubdirectRelation (P.constraint selected).relation)
    (i : (P.constraint selected).Index) [Finite (A ((P.constraint selected).scope i))]
    (hrect : Relations.RectangularAt (P.constraint selected).relation i)
    (hw : IsSpecialWeakNearUnanimity (w ((P.constraint selected).scope i))) (hk : 2 ≤ k)
    {B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
      (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))}
    (hB : Relations.IsBridge
      (Relations.coordinateCongruence (fun i => w ((P.constraint selected).scope i))
        hcritical.meet_irreducible.closed hsub i hrect)
      (Relations.coordinateCongruence (fun i => w ((P.constraint selected).scope i))
        hcritical.meet_irreducible.closed hsub i hrect) B)
    (hfull : Relations.bridgeDiagonal B = Set.univ) :
    ∃ p : ℕ, p.Prime ∧ IsIdempotent (sumOperation (G := ZMod p) (k := k)) ∧
      ∃ ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × ZMod p),
        (P.constraint selected).relation ⊂ Prod.fst '' ζ ∧
        (primeReplacement P selected ζ).PreservedBy
          (extendedOperations w (sumOperation (G := ZMod p) (k := k))) ∧
        ∀ a : ∀ x, A x,
          extendAssignment a (0 : ZMod p) ∈ (primeReplacement P selected ζ).Solutions ↔
            a ∈ P.Solutions := by
  obtain ⟨p, hp, hid, ζ, hζ, hstrict, hzero⟩ :=
    hcritical.exists_prime_constraint_extension hsub i hrect hw hk hB hfull
  exact ⟨p, hp, hid, ζ, hstrict, primeReplacement_preserved selected hP hζ,
    primeReplacement_zero_section P selected ζ hzero⟩

end ImpDichotomy.CSP.Heterogeneous
