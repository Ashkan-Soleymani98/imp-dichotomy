import ImpDichotomy.Complexity.MachineActiveMixedLinearOutputs
import ImpDichotomy.Complexity.FiniteFieldAffineTransport

/-!
# Independent affine output in the literal quotient prime coordinates

The active coordinate equivalence is bijective. Consequently the decoded
output directions remain independent in the original chosen quotient
witness coordinates, and their affine translate is exact.
-/

namespace ImpDichotomy.Complexity.ActiveLinearAffineOutputMachine

open Algebra CSP LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem coordinate_card (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (p : ℕ) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) :
    Fintype.card (ActiveLinearCoordinateMachine.PrimeSlot w hm P hclosed hne p)=
      (ActiveLinearCoordinateMachine.columns w hm p raw).length := by
  simpa using Fintype.card_congr (ActiveLinearCoordinateMachine.coordinateEquivalence w hm P hclosed hne p raw hraw)

theorem output_actual_coordinate_spec (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ) [Fact p.Prime]
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) :
    FiniteFieldBasisMachine.TransportedAffineOutputSpec
      ((PrimeSparseMatrixMachine.equations p (data w hm R p raw)).map
        (PrimeSparseMatrixMachine.vectorEquation p (data w hm R p raw).1))
      (PrimeAffineOutputMachine.decodeOutput p (output w hm R p raw).2)
      (ActiveLinearCoordinateMachine.linearEquivalence w hm P hclosed hne p raw hraw) :=
  (output_spec w hm R p raw).transport (ActiveLinearCoordinateMachine.linearEquivalence w hm P hclosed hne p raw hraw)

end ImpDichotomy.Complexity.ActiveLinearAffineOutputMachine
