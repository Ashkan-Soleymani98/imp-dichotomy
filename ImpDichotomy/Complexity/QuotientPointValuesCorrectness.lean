import ImpDichotomy.Complexity.MachineQuotientAssignment

/-! # The emitted particular coordinates satisfy the original sparse equations -/

namespace ImpDichotomy.Complexity.QuotientPointValueMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem value_canonical (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D)) (col : ℕ) :
    ((value w hm R p (col,raw) : ZMod p)).val=value w hm R p (col,raw) := by
  have hc (xs : List (ZMod p)) (i : ℕ) :
      ((((xs.map ZMod.val)[i]?).getD 0 : ℕ) : ZMod p).val=((xs.map ZMod.val)[i]?).getD 0 := by
    rw [List.getElem?_map]
    cases h : xs[i]? <;>
      simp only [h,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,Nat.cast_zero,ZMod.natCast_zmod_val,ZMod.val_zero]
  dsimp only [value]
  split_ifs
  · exact hc (PrimeAffineOutputMachine.fieldOutput p (ActiveLinearAffineOutputMachine.data w hm R p raw)).1.2 _
  · simp

noncomputable def values (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : ∀ p : ℕ,ℕ → ZMod p := by
  classical
  exact fun p col => if hp : p∈primePalette w hm then
    letI : Fact p.Prime:=⟨primePalette_primes w hm hp⟩
    (value w hm R p (col,raw) : ZMod p) else 0

theorem values_at_prime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ)
    (hp : p∈primePalette w hm) [Fact p.Prime] (raw : ScopedInstanceMachine.Data (D := D)) (col : ℕ) :
    values w hm R raw p col=(value w hm R p (col,raw) : ZMod p) := by
  classical
  simp only [values,dif_pos hp]

theorem values_at_columns (w : (Fin m → D) → D) (hm : 2 ≤ m) (R p : ℕ)
    (hp : p∈primePalette w hm) [Fact p.Prime] (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (h : (ActiveMixedLinearOutputMachine.run w hm R raw).1=true) :
    ∃ x : Fin (ActiveLinearCoordinateMachine.columns w hm p raw).length → ZMod p,
      (∀ e∈PrimeSparseMatrixMachine.equations p (ActiveLinearAffineOutputMachine.data w hm R p raw),
        CSP.FiniteFieldColumnElimination.Holds
          (PrimeSparseMatrixMachine.vectorEquation p (ActiveLinearCoordinateMachine.columns w hm p raw) e) x) ∧
      ∀ i,values w hm R raw p ((ActiveLinearCoordinateMachine.columns w hm p raw).get i)=x i := by
  have hpoint:=ActiveMixedLinearOutputMachine.block_point_success w hm R raw ⟨p,hp⟩ h
  obtain ⟨x,hx,harray⟩:=successful_point w hm R p raw hpoint
  refine ⟨x,hx,?_⟩
  intro i
  rw [values_at_prime w hm R p hp raw,value_of_point w hm R p raw
    (ActiveLinearCoordinateMachine.columns_nodup_represents w hm p P raw hraw) x harray i,ZMod.natCast_zmod_val]

theorem values_satisfy (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (h : (ActiveMixedLinearOutputMachine.run w hm R raw).1=true) :
    ∀ e∈(program w hm R raw).2.2,e.Holds (values w hm R raw) := by
  intro e he
  have hp:=program_primes w hm raw e he
  letI : Fact e.1.Prime:=⟨primePalette_primes w hm hp⟩
  obtain ⟨x,hx,hvalues⟩:=values_at_columns w hm R e.1 hp P raw hraw h
  have hem : e∈PrimeSparseMatrixMachine.equations e.1 (ActiveLinearAffineOutputMachine.data w hm R e.1 raw) :=
    List.mem_filter.mpr ⟨he,by simp [PrimeSparseMatrixMachine.hasPrime]⟩
  have hrow:=hx e hem
  have hfun : (fun i => values w hm R raw e.1 ((ActiveLinearCoordinateMachine.columns w hm e.1 raw).get i))=x := funext hvalues
  rw [←hfun] at hrow
  exact (PrimeSparseMatrixMachine.vectorEquation_holds_iff e.1 _
    (ActiveLinearCoordinateMachine.columns_nodup_represents w hm e.1 P raw hraw) e
    (ActiveLinearAffineOutputMachine.own_prime_terms w hm e.1 P hclosed hne hbound raw hraw e hem) _).mp hrow

end ImpDichotomy.Complexity.QuotientPointValueMachine
