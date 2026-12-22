import ImpDichotomy.Complexity.MachineMaintainedPrimeCut

/-!
# Actual fixed-prime scan for an eligible nonzero learned cut

Every prime slice uses all maintained anchors. A candidate is selected only
after the nonzero-parameter-coefficient test and actual dual success. Absence
reports only absence of an eligible candidate; global emptiness requires the
separate actual crucial-image theorem and chart invariants.
-/

namespace ImpDichotomy.Complexity.MaintainedMixedCutMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Context := MaintainedPrimeLearningMachine.Context (D := D)
abbrev encoding := MaintainedPrimeLearningMachine.contextEncoding (D := D)
abbrev Result := Bool×IndexedPrimeEquationMachine.Equation
abbrev resultEncoding := AffineSparseEquationMachine.resultEncoding
def fallback : Result := (false,(0,(0,[])))

noncomputable def primeCandidate (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (q : primePalette w hm) : Context (D := D)→Result := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  exact MaintainedPrimeCutMachine.candidate q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve

noncomputable def primeCandidateComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve)
    (q : primePalette w hm) :
    TM2ComputableInPolyTime (encoding (D := D)) resultEncoding (primeCandidate w hm solve q) := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  exact MaintainedPrimeCutMachine.computableInPolyTime q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve hsolve

noncomputable def functions (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) :=
  (primePalette w hm).attach.toList.map (primeCandidate w hm solve)

noncomputable def candidates (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D)) : List Result :=
  EncodedFiniteFamilyMachine.run (functions w hm solve) context

noncomputable def candidatesComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D)) (FoldMachine.listEncoding resultEncoding) (candidates w hm solve) := by
  have hfs : ∀f∈functions w hm solve,Nonempty (TM2ComputableInPolyTime (encoding (D := D)) resultEncoding f) := by
    intro f hf
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
    exact ⟨primeCandidateComputableInPolyTime w hm solve hsolve q⟩
  exact EncodedFiniteFamilyMachine.computableInPolyTime _ _ ProductMachine.Symbol.separator (functions w hm solve)
    (fun f hf=>Classical.choice (hfs f hf))

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D)) : Result :=
  (FindFirstMachine.select Prod.fst fallback (candidates w hm solve context)).2

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D)) resultEncoding (run w hm solve) := by
  have hs := MachineComposition.comp (candidatesComputableInPolyTime w hm solve hsolve)
    (FindFirstMachine.computableInPolyTime resultEncoding fallback Prod.fst
      (productFirstTotalComputableInPolyTime finEncodingBoolBool IndexedPrimeEquationMachine.equationEncoding))
  exact MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool resultEncoding)

theorem mem_candidates_iff (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D)) (r : Result) :
    r∈candidates w hm solve context ↔ ∃q : primePalette w hm,primeCandidate w hm solve q context=r := by
  simp only [candidates,functions,EncodedFiniteFamilyMachine.run,List.map_map,Function.comp_def,List.mem_map,
    Finset.mem_toList,Finset.mem_attach,true_and]

theorem selected_prime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (h : (run w hm solve context).1=true) :
    ∃q : primePalette w hm,run w hm solve context=primeCandidate w hm solve q context ∧
      (primeCandidate w hm solve q context).1=true := by
  have hmember : run w hm solve context∈candidates w hm solve context := by
    rcases FindFirstMachine.select_payload Prod.fst fallback (candidates w hm solve context) with heq|hm
    · have hf : (run w hm solve context).1=false := congrArg Prod.fst heq
      rw [h] at hf
      cases hf
    · exact hm
  obtain ⟨q,hq⟩ := (mem_candidates_iff w hm solve context _).mp hmember
  exact ⟨q,hq.symm,hq.symm ▸ h⟩

private theorem selection_false_iff (xs : List Result) :
    (FindFirstMachine.select Prod.fst fallback xs).2.1=false ↔ ∀r∈xs,r.1=false := by
  induction xs with
  | nil => simp [FindFirstMachine.select,fallback]
  | cons r xs ih => rcases r with ⟨flag,eq⟩; cases flag <;> simp [FindFirstMachine.select,ih]

theorem absent_prime_flags (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D))
    (h : (run w hm solve context).1=false) :
    ∀q : primePalette w hm,(primeCandidate w hm solve q context).1=false := by
  have hall := (selection_false_iff (candidates w hm solve context)).mp h
  intro q
  exact hall _ ((mem_candidates_iff w hm solve context _).mpr ⟨q,rfl⟩)

end ImpDichotomy.Complexity.MaintainedMixedCutMachine
