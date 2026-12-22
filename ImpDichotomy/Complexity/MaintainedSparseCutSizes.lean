import ImpDichotomy.Complexity.MachineMaintainedLinearRound
import ImpDichotomy.Complexity.MaintainedPrimeRefreshSizes

/-!
# Source-only bounds for newly learned sparse rows

The sparse writer copies original reference column names. All other output
numbers are residues in one fixed finite prime field. Consequently a newly
appended row has a bound depending on the reference alone, independently of
the number or size of previously retained equations.
-/

namespace ImpDichotomy.Complexity.AffineSparseEquationMachine

open Computability IndexedPrimeEquationMachine

variable (p : ℕ) [Fact p.Prime]

theorem terms_encoded_length_le (columns : List ℕ) (coefficients : List (ZMod p)) :
    ((FoldMachine.listEncoding termEncoding).encode (terms p (columns,coefficients))).length ≤
      (UnboundedParserMachine.natListEncoding.encode columns).length+
        columns.length*(MaintainedPrimeRefreshMachine.scalarWordBound p+1) := by
  have h (xs : List ℕ) (start : ℕ) :
      (FoldMachine.encodeList termEncoding (IndexedContextMapMachine.mapFrom (termEntry p) coefficients start xs)).length ≤
        (FoldMachine.encodeList finEncodingNatBool xs).length+
          xs.length*(MaintainedPrimeRefreshMachine.scalarWordBound p+1) := by
    induction xs generalizing start with
    | nil => simp only [IndexedContextMapMachine.mapFrom,FoldMachine.encodeList_nil,List.length_nil,Nat.zero_mul,Nat.zero_add,le_refl]
    | cons x xs ih =>
      have hc : (finEncodingNatBool.encode ((coefficients[start]?.getD 0).val)).length ≤
          MaintainedPrimeRefreshMachine.scalarWordBound p :=
        Finset.le_sup (f := fun a : ZMod p=>(finEncodingNatBool.encode a.val).length) (Finset.mem_univ _)
      have ht := ih (start+1)
      simp only [IndexedContextMapMachine.mapFrom,FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons]
      have he : (termEncoding.encode (termEntry p (x,(start,coefficients)))).length=
          (finEncodingNatBool.encode x).length+(finEncodingNatBool.encode ((coefficients[start]?.getD 0).val)).length+1 :=
        ProductMachine.encoding_length _ _ _
      rw [he]
      simp only [Nat.add_mul,Nat.one_mul]
      omega
  exact h columns 0

noncomputable def rowBudget (columns : List ℕ) : ℕ :=
  (UnboundedParserMachine.natListEncoding.encode columns).length+
    columns.length*(MaintainedPrimeRefreshMachine.scalarWordBound p+1)+
    (finEncodingNatBool.encode p).length+MaintainedPrimeRefreshMachine.scalarWordBound p+2

theorem write_row_encoded_length_le (input : List ℕ×AffineEquationTransportMachine.Input (F := ZMod p)) :
    (equationEncoding.encode (write p input).2).length ≤ rowBudget p input.1 := by
  let result := AffineEquationTransportMachine.transport input.2
  have ht := terms_encoded_length_le p input.1 result.2.2
  have hb : (finEncodingNatBool.encode result.2.1.val).length ≤ MaintainedPrimeRefreshMachine.scalarWordBound p :=
    Finset.le_sup (f := fun a : ZMod p=>(finEncodingNatBool.encode a.val).length) (Finset.mem_univ _)
  change (equationEncoding.encode (p,(result.2.1.val,terms p (input.1,result.2.2)))).length ≤ _
  rw [equationEncoding,ProductMachine.encoding_length,ProductMachine.encoding_length]
  dsimp only [rowBudget]
  omega

end ImpDichotomy.Complexity.AffineSparseEquationMachine

namespace ImpDichotomy.Complexity.MaintainedMixedCutMachine

open Computability Algebra LinearKernelWitnessCatalogue LinearEquationDictionary IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

noncomputable def rowBudget (w : (Fin m→D)→D) (hm : 2 ≤ m) (reference : ScopedInstanceMachine.Data (D := D)) : ℕ :=
  (primePalette w hm).attach.sup (fun q=>by
    letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
    exact AffineSparseEquationMachine.rowBudget q.val (ActiveLinearCoordinateMachine.columns w hm q.val reference))

theorem selected_row_encoded_length_le (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (h : (run w hm solve context).1=true) :
    (equationEncoding.encode (run w hm solve context).2).length ≤ rowBudget w hm context.1.2 := by
  obtain ⟨q,hnonzero,hdual,heq⟩ := selected_nonzero_sparse w hm solve context h
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  rw [heq]
  exact (AffineSparseEquationMachine.write_row_encoded_length_le q.val _).trans
    (Finset.le_sup (f := fun q : primePalette w hm=>by
      letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
      exact AffineSparseEquationMachine.rowBudget q.val (ActiveLinearCoordinateMachine.columns w hm q.val context.1.2))
      (Finset.mem_attach _ q))

noncomputable def columnLengthPolynomial (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) : Polynomial ℕ :=
  let h := ActiveLinearCoordinateMachine.columnsComputableInPolyTime w hm p
  Polynomial.X+Polynomial.C (MachineComposition.pushBound h.tm)*h.time

theorem columns_encoded_length_le (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ)
    (reference : ScopedInstanceMachine.Data (D := D)) :
    (UnboundedParserMachine.natListEncoding.encode (ActiveLinearCoordinateMachine.columns w hm p reference)).length ≤
      (columnLengthPolynomial w hm p).eval ((ScopedInstanceMachine.encoding (D := D)).encode reference).length := by
  let h := ActiveLinearCoordinateMachine.columnsComputableInPolyTime w hm p
  have ho := MachineComposition.outputsInTime_length h.tm _ _ _ (h.outputsFun reference)
  simp only [List.length_map] at ho
  simpa only [columnLengthPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Nat.mul_comm] using ho

noncomputable def primeRowPolynomial (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) : Polynomial ℕ := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  exact columnLengthPolynomial w hm q.val*Polynomial.C (MaintainedPrimeRefreshMachine.scalarWordBound q.val+2)+
    Polynomial.C ((finEncodingNatBool.encode q.val).length+MaintainedPrimeRefreshMachine.scalarWordBound q.val+2)

theorem primeRowBudget_le (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm)
    (reference : ScopedInstanceMachine.Data (D := D)) :
    letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
    AffineSparseEquationMachine.rowBudget q.val (ActiveLinearCoordinateMachine.columns w hm q.val reference) ≤
      (primeRowPolynomial w hm q).eval ((ScopedInstanceMachine.encoding (D := D)).encode reference).length := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  have hc := columns_encoded_length_le w hm q.val reference
  have hn := FoldMachine.length_le_encodeList_length finEncodingNatBool (ActiveLinearCoordinateMachine.columns w hm q.val reference)
  have hn' := hn.trans hc
  have hmul := Nat.mul_le_mul_right (MaintainedPrimeRefreshMachine.scalarWordBound q.val+1) hn'
  dsimp only [AffineSparseEquationMachine.rowBudget]
  simp only [primeRowPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  nlinarith

noncomputable def rowPolynomial (w : (Fin m→D)→D) (hm : 2 ≤ m) : Polynomial ℕ :=
  (primePalette w hm).attach.sum (primeRowPolynomial w hm)

theorem rowBudget_le_polynomial (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (reference : ScopedInstanceMachine.Data (D := D)) :
    rowBudget w hm reference ≤ (rowPolynomial w hm).eval ((ScopedInstanceMachine.encoding (D := D)).encode reference).length := by
  apply Finset.sup_le
  intro q hq
  exact (primeRowBudget_le w hm q reference).trans (by
    rw [rowPolynomial,Polynomial.eval_finset_sum]
    exact Finset.single_le_sum
      (f := fun q : primePalette w hm=>(primeRowPolynomial w hm q).eval ((ScopedInstanceMachine.encoding (D := D)).encode reference).length)
      (fun i hi=>Nat.zero_le _) hq)

end ImpDichotomy.Complexity.MaintainedMixedCutMachine
