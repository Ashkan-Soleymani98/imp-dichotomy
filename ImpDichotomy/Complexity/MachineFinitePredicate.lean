import ImpDichotomy.Complexity.MachineFiniteWordLanguage

/-!
# Actual predicates on fixed finite encoded carriers

The input carrier and its encoding are fixed program parameters. A finite
word automaton recognizes exactly the encodings on which the predicate is
true, with an actual linear scan bound. The varying input is still scanned;
neither its encoded word nor an unbounded value is placed in finite control.
-/

namespace ImpDichotomy.Complexity.FinitePredicateMachine

open Turing Computability

variable {A : Type} [Fintype A]

noncomputable def dictionary (ea : FinEncoding A) (predicate : A → Bool) : List (List ea.Γ) := by
  classical
  exact ((Finset.univ : Finset A).toList.filter predicate).map ea.encode

theorem mem_dictionary_iff (ea : FinEncoding A) (predicate : A → Bool) (a : A) :
    ea.encode a ∈ dictionary ea predicate ↔ predicate a = true := by
  classical
  simp only [dictionary, List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a', ha', heq⟩
    have ha : a' = a := ea.toEncoding.encode_injective heq
    exact ha ▸ ha'
  · intro ha
    exact ⟨a, ha, rfl⟩

noncomputable def computableInPolyTime (ea : FinEncoding A) (predicate : A → Bool) :
    TM2ComputableInPolyTime ea finEncodingBoolBool predicate := by
  classical
  letI := ea.ΓFin
  let h := FiniteWordLanguageMachine.computableInPolyTime (dictionary ea predicate)
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun a := by
      have heq : decide (ea.encode a ∈ dictionary ea predicate) = predicate a := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, mem_dictionary_iff]
      simpa only [listEncoding, heq] using h.outputsFun (ea.encode a)
  }

end ImpDichotomy.Complexity.FinitePredicateMachine
