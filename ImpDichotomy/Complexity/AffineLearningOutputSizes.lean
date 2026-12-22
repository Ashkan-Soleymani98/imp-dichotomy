import ImpDichotomy.Complexity.AffineLearningRawCorrectness

/-!
# Exact all-input affine-learner output lengths

Unit declarations fix the number of coordinates. Both the outside anchor
and coefficient word have exactly this length, independently of oracle
answers and alphabet completeness. Field elements use singleton letters,
so the complete encoded equation has exactly `4*n+3` symbols.
-/

namespace ImpDichotomy.Complexity.AnchoredAffineLearningMachine

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem vector_encoded_length (word : List F) :
    ((vectorEncoding (F := F)).encode word).length=2*word.length := by
  change (FoldMachine.encodeList (singletonEncoding F) word).length=2*word.length
  induction word with
  | nil => rfl
  | cons a word ih =>
    simp only [FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons]
    change 1+_+1=2*(word.length+1)
    rw [ih]
    omega

theorem equation_encoded_length (data : List F×(List F×F)) :
    ((equationEncoding (F := F)).encode data).length=2*data.1.length+2*data.2.1.length+3 := by
  rw [equationEncoding,ProductMachine.encoding_length,ProductMachine.encoding_length,
    vector_encoded_length,vector_encoded_length]
  change _+(_+1+1)+1=_
  omega

end ImpDichotomy.Complexity.AnchoredAffineLearningMachine

namespace ImpDichotomy.Complexity.AffineLearningMachine

variable {F C : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem unit_word_eq_replicate (cols : List Unit) : cols=List.replicate cols.length () := by
  induction cols with
  | nil => rfl
  | cons a cols ih =>
    cases a
    simp only [List.length_cons,List.replicate_succ,←ih]

theorem fullEquation_lengths (alphabet : List F) (oracle : List F×C→Bool) (input : List Unit×C) :
    (fullEquation alphabet oracle input).1.length=input.1.length ∧
      (fullEquation alphabet oracle input).2.1.length=input.1.length := by
  have h := fullEquation_word_lengths (n := input.1.length) alphabet oracle input.2
  have hc := unit_word_eq_replicate input.1
  rw [←hc] at h
  exact h

theorem fullEquation_anchor_length (alphabet : List F) (oracle : List F×C→Bool) (input : List Unit×C) :
    (fullEquation alphabet oracle input).1.length=input.1.length :=
  (fullEquation_lengths alphabet oracle input).1

theorem fullEquation_coefficients_length (alphabet : List F) (oracle : List F×C→Bool) (input : List Unit×C) :
    (fullEquation alphabet oracle input).2.1.length=input.1.length :=
  (fullEquation_lengths alphabet oracle input).2

theorem fullEquation_anchor_length_le (alphabet : List F) (oracle : List F×C→Bool) (input : List Unit×C) :
    (fullEquation alphabet oracle input).1.length ≤ input.1.length :=
  (fullEquation_anchor_length alphabet oracle input).le

theorem fullEquation_coefficients_length_le (alphabet : List F) (oracle : List F×C→Bool) (input : List Unit×C) :
    (fullEquation alphabet oracle input).2.1.length ≤ input.1.length :=
  (fullEquation_coefficients_length alphabet oracle input).le

theorem fullEquation_encoded_length (alphabet : List F) (oracle : List F×C→Bool) (input : List Unit×C) :
    ((AnchoredAffineLearningMachine.equationEncoding (F := F)).encode (fullEquation alphabet oracle input)).length=
      4*input.1.length+3 := by
  rw [AnchoredAffineLearningMachine.equation_encoded_length,fullEquation_anchor_length,
    fullEquation_coefficients_length]
  omega

theorem fullEquation_encoded_length_le (alphabet : List F) (oracle : List F×C→Bool) (input : List Unit×C) :
    ((AnchoredAffineLearningMachine.equationEncoding (F := F)).encode (fullEquation alphabet oracle input)).length ≤
      4*input.1.length+3 :=
  (fullEquation_encoded_length alphabet oracle input).le

end ImpDichotomy.Complexity.AffineLearningMachine
