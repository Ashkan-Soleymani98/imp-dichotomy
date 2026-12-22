import ImpDichotomy.Complexity.RowSpanWitnessCorrectness

/-! # Explicit finite-family form of the actual coefficient witness -/

namespace ImpDichotomy.Complexity.RowSpanWitnessMachine

open LinearAlgebra

theorem solve_ofFn_sound {n K : ℕ} (rows : Fin K → Row n) (q : Row n)
    (h : (solve (List.replicate n (), ((List.ofFn rows).map RationalRowMachine.canonicalRow,RationalRowMachine.canonicalRow q))).1=true) :
    ∃ c : Fin K → ℚ,
      solve (List.replicate n (), ((List.ofFn rows).map RationalRowMachine.canonicalRow,RationalRowMachine.canonicalRow q))=
        (true,List.ofFn (fun i => RationalCoefficient.ofRat (c i))) ∧ (∑ i : Fin K,c i • rows i)=q := by
  obtain ⟨c0,hout,hcomb⟩:=solve_sound (List.ofFn rows) q h
  let hlen : (List.ofFn rows).length=K := List.length_ofFn
  let c : Fin K → ℚ := fun i => c0 (Fin.cast hlen.symm i)
  have hcoeff : List.ofFn (fun i => RationalCoefficient.ofRat (c0 i))=
      List.ofFn (fun i => RationalCoefficient.ofRat (c i)) := List.ofFn_congr hlen _
  refine ⟨c,by rw [hout,hcoeff],?_⟩
  unfold rowCombination at hcomb
  rw [← (finCongr hlen.symm).sum_comp] at hcomb
  have hget (i : Fin K) : (List.ofFn rows).get (Fin.cast hlen.symm i)=rows i := by simp
  change (∑ i : Fin K,c i • (List.ofFn rows).get (Fin.cast hlen.symm i))=q at hcomb
  simpa only [hget] using hcomb

end ImpDichotomy.Complexity.RowSpanWitnessMachine
