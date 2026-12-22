import ImpDichotomy.Complexity.MachineMaintainedMixedCut
import ImpDichotomy.Complexity.MaintainedPrimeCutCorrectness

/-! # Exact selected-prime and absent-candidate cases of the actual scan -/

namespace ImpDichotomy.Complexity.MaintainedMixedCutMachine

open Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem selected_nonzero_sparse (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (h : (run w hm solve context).1=true) :
    ∃q : primePalette w hm,
      letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
      MaintainedPrimeCutMachine.hasNonzero q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve context=true ∧
      (MaintainedPrimeCutMachine.sparse q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve context).1=true ∧
      (run w hm solve context).2=
        (MaintainedPrimeCutMachine.sparse q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve context).2 := by
  obtain ⟨q,hq,hflag⟩ := selected_prime w hm solve context h
  refine ⟨q,?_⟩
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  have hparts : MaintainedPrimeCutMachine.hasNonzero q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve context=true ∧
      (MaintainedPrimeCutMachine.sparse q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve context).1=true := by
    simpa only [primeCandidate,MaintainedPrimeCutMachine.candidate,Bool.and_eq_true] using hflag
  have heq := congrArg (fun r : Result=>r.2) hq
  exact ⟨hparts.1,hparts.2,by simpa only [primeCandidate,MaintainedPrimeCutMachine.candidate] using heq⟩

/-- An absent flag states only these per-prime facts. Concluding global
emptiness additionally needs the actual crucial-image classification. -/
theorem absent_cases (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (h : (run w hm solve context).1=false) (q : primePalette w hm) :
    letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
    MaintainedPrimeCutMachine.hasNonzero q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve context=false ∨
      (MaintainedPrimeCutMachine.sparse q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve context).1=false := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  have hflag := absent_prime_flags w hm solve context h q
  cases hn : MaintainedPrimeCutMachine.hasNonzero q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve context
  · exact Or.inl rfl
  · cases hd : (MaintainedPrimeCutMachine.sparse q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve context).1
    · exact Or.inr rfl
    · simp only [primeCandidate,MaintainedPrimeCutMachine.candidate,hn,hd,Bool.true_and] at hflag
      cases hflag

theorem selected_needsCut (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (h : (run w hm solve context).1=true) :
    ∃q : primePalette w hm,
      letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
      MaintainedPrimeLearningMachine.needsCut q.val w hm solve context=true ∧
      (MaintainedPrimeLearningMachine.learned q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve context).2.2=1 := by
  obtain ⟨q,hn,hd,heq⟩ := selected_nonzero_sparse w hm solve context h
  refine ⟨q,?_⟩
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  have hc := MaintainedPrimeCutMachine.hasNonzero_needsCut q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve context hn
  exact ⟨hc,MaintainedPrimeLearningMachine.learned_target_one q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve context hc⟩

end ImpDichotomy.Complexity.MaintainedMixedCutMachine
