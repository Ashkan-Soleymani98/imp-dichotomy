import ImpDichotomy.Complexity.MachinePolynomialMarkers
import ImpDichotomy.Complexity.MachineFilterReencode

/-! # Actual predecessor of an explicitly represented unary loop bound -/

namespace ImpDichotomy.Complexity.MarkerTailMachine

open Turing Computability

abbrev Token := FoldMachine.ListSymbol Empty

def filter : FiniteFilter Token Token Bool where
  start := false
  step seen token := (true,if seen then some token else none)
  accept _ := true

theorem seen_run (xs : List Token) : filter.runFrom true xs = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [FiniteFilter.runFrom_cons]
    change (List.cons a) <$> filter.runFrom true xs = _
    rw [ih]
    rfl

theorem run_encode (xs : List Unit) :
    filter.run (PolynomialMarkerMachine.encoding.encode xs) =
      some (PolynomialMarkerMachine.encoding.encode xs.tail) := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    change filter.runFrom false (.separator::PolynomialMarkerMachine.encoding.encode xs) = _
    rw [FiniteFilter.runFrom_cons]
    change filter.runFrom true (PolynomialMarkerMachine.encoding.encode xs) = _
    exact seen_run _

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime PolynomialMarkerMachine.encoding PolynomialMarkerMachine.encoding List.tail :=
  encodedFiniteFilterComputableInPolyTime _ _ List.tail filter run_encode

end ImpDichotomy.Complexity.MarkerTailMachine
