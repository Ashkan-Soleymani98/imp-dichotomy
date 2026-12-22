import ImpDichotomy.Complexity.NonlinkedImageEquationSizes
import ImpDichotomy.Complexity.CrucialRepresentativeSourceSize

/-!
# Fixed-reference size bound for the actual crucial-query equation batch

The query is the literal maximal-deletion first-representative output.
The bound is independent of all retained chart rows and probe values.
-/

namespace ImpDichotomy.Complexity.NonlinkedImageEquationMachine

open Turing Computability

variable {D : Type} [Fintype D] [DecidableEq D] {m R : ℕ}

noncomputable def crucialBatchSizePolynomial (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) : Polynomial ℕ :=
  (rowsSizePolynomial w hm solve hsolve).comp
    (CrucialRepresentativeSourceSize.sourceQuerySizePolynomial (R := R) w)

theorem maintained_rows_encoded_length_le_source (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve)
    (input : MaintainedEquationChartMachine.Input (D := D)) :
    (rowsEncoding.encode (rows w hm solve (MaintainedLinearRoundMachine.query w hm R solve input))).length ≤
      (crucialBatchSizePolynomial (R := R) w hm solve hsolve).eval
        ((ScopedInstanceMachine.encoding (D := D)).encode input.2).length :=
  rows_encoded_length_le_reference w hm solve hsolve _
    (CrucialRepresentativeSourceSize.sourceQuerySizePolynomial (R := R) w) _
    (CrucialRepresentativeSourceSize.maintained_query_encoded_length_le_source w hm solve input)

end ImpDichotomy.Complexity.NonlinkedImageEquationMachine
