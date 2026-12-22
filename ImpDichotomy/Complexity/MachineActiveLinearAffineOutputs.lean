import ImpDichotomy.Complexity.ActiveLinearCoordinateEquivalence
import ImpDichotomy.Complexity.MachinePrimeAffineOutputs
import ImpDichotomy.Complexity.FiniteFieldAffineSpec

/-! # Actual affine outputs using exactly the active coordinates of one prime -/

namespace ImpDichotomy.Complexity.ActiveLinearAffineOutputMachine

open Turing Computability MachineComposition Algebra CSP LinearEquationDictionary IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

noncomputable def data (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : Output :=
  (ActiveLinearCoordinateMachine.columns w hm p raw,(program w hm R raw).2.2)

noncomputable def dataComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) outputEncoding (data w hm R p) := by
  have he:=MachineComposition.comp (programComputableInPolyTime w hm R)
    (productSecondTotalComputableInPolyTime finEncodingBoolBool outputEncoding)
  have hr:=MachineComposition.comp he (productSecondTotalComputableInPolyTime UnboundedParserMachine.natListEncoding
    (FoldMachine.listEncoding equationEncoding))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (ActiveLinearCoordinateMachine.columnsComputableInPolyTime w hm p) hr

noncomputable def gaussian (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D)) : Bool := PrimeSparseMatrixMachine.solve p (data w hm R p raw)

noncomputable def gaussianComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime] :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool (gaussian w hm R p) :=
  MachineComposition.comp (dataComputableInPolyTime w hm R p) (PrimeSparseMatrixMachine.solveComputableInPolyTime p)

noncomputable def output (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D)) : ℕ × PrimeAffineOutputMachine.NaturalOutput :=
  PrimeAffineOutputMachine.output p (data w hm R p raw)

noncomputable def computableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime] :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) PrimeAffineOutputMachine.taggedEncoding (output w hm R p) :=
  MachineComposition.comp (dataComputableInPolyTime w hm R p) (PrimeAffineOutputMachine.computableInPolyTime p)

theorem own_prime_terms (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ) [Fact p.Prime]
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (e : Equation) (he : e∈PrimeSparseMatrixMachine.equations p (data w hm R p raw))
    (t : SparseTerm) (ht : t∈e.2.2) : t.1∈(data w hm R p raw).1 := by
  obtain ⟨he,hprime⟩:=List.mem_filter.mp he
  have hp : e.1=p := of_decide_eq_true hprime
  have h:=ActiveLinearCoordinateMachine.program_active_refs w hm P hclosed hne hbound raw hraw e he t ht
  rw [hp] at h
  exact h

theorem gaussian_correct (w : (Fin m → D) → D) (hm : 2 ≤ m) (p : ℕ) [Fact p.Prime]
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    gaussian w hm R p raw=true ↔ ∃ values : ℕ → ZMod p,
      ∀ e∈(program w hm R raw).2.2,e.1=p → PrimeSparseMatrixMachine.SparseHolds p e values := by
  rw [gaussian,PrimeSparseMatrixMachine.solve_eq_true_iff _ _
    (ActiveLinearCoordinateMachine.columns_nodup_represents w hm p P raw hraw)
    (own_prime_terms w hm p P hclosed hne hbound raw hraw)]
  constructor
  · rintro ⟨values,hvalues⟩
    refine ⟨values,?_⟩
    intro e he hp
    exact hvalues e (List.mem_filter.mpr ⟨he,by simpa only [PrimeSparseMatrixMachine.hasPrime,decide_eq_true_eq] using hp⟩)
  · rintro ⟨values,hvalues⟩
    refine ⟨values,?_⟩
    intro e he
    obtain ⟨he,hp⟩:=List.mem_filter.mp he
    exact hvalues e he (of_decide_eq_true hp)

theorem output_spec (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D)) :
    FiniteFieldBasisMachine.AffineOutputSpec
      ((PrimeSparseMatrixMachine.equations p (data w hm R p raw)).map
        (PrimeSparseMatrixMachine.vectorEquation p (data w hm R p raw).1))
      (PrimeAffineOutputMachine.decodeOutput p (output w hm R p raw).2) := by
  rw [output,PrimeAffineOutputMachine.decode_output]
  exact FiniteFieldBasisMachine.output_affine_spec _

end ImpDichotomy.Complexity.ActiveLinearAffineOutputMachine
