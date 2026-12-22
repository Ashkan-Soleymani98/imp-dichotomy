import ImpDichotomy.Complexity.MachineCrucialRound

/-! # Exact all-array progress and terminal trial coverage of actual rounds -/

namespace ImpDichotomy.Complexity.CrucialRoundMachine

open Computability

variable {D : Type} [Fintype D] [DecidableEq D]

theorem candidates_ofFn (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :
    candidates solve input=List.ofFn (fun i : Fin input.2.length => candidate solve (input.2.get i,(i.val,input))) := by
  have h := RationalRowMachine.mapFrom_ofFn (candidate solve) input 0 input.2.length input.2.get
  rw [List.ofFn_get] at h
  simpa only [candidates,Nat.zero_add] using h

private theorem select_payload_false_iff (xs : List (Result (D := D))) :
    (FindFirstMachine.select Prod.fst (false,[]) xs).2.1=false ↔ ∀x∈xs,x.1=false := by
  induction xs with
  | nil => simp [FindFirstMachine.select]
  | cons x xs ih =>
    rcases x with ⟨flag,state⟩
    cases flag <;> simp [FindFirstMachine.select,ih]

theorem selected_mem (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D))
    (h : (selected solve input).1=true) : selected solve input∈candidates solve input := by
  rcases FindFirstMachine.select_payload Prod.fst (false,[]) (candidates solve input) with heq|hm
  · have hh : (selected solve input).1=false := congrArg Prod.fst heq
    rw [h] at hh
    cases hh
  · exact hm

theorem round_changed (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D))
    (h : (round solve input).1=true) :
    ∃i : Fin input.2.length,
      round solve input=candidate solve (input.2.get i,(i.val,input)) ∧
      (input.2.get i).1=true ∧
      CrucialMaskMachine.minimal (input.2,((input.2.get i).2,input.1.2.2.1))=true ∧
      CrucialFibreCoverageMachine.full solve (input.1.1,
        CrucialMaskMachine.query (input.1.2,trial (input.2.get i,(i.val,input))))=false := by
  have hs : (selected solve input).1=true := by
    unfold round at h
    split_ifs at h with hc
    · exact hc
  have hm := selected_mem solve input hs
  rw [candidates_ofFn] at hm
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
  have hcandidate : (candidate solve (input.2.get i,(i.val,input))).1=true := by rw [hi]; exact hs
  have hparts : (input.2.get i).1=true ∧
      CrucialMaskMachine.minimal (input.2,((input.2.get i).2,input.1.2.2.1))=true ∧
      CrucialFibreCoverageMachine.full solve (input.1.1,
        CrucialMaskMachine.query (input.1.2,trial (input.2.get i,(i.val,input))))=false := by
    simpa only [candidate,Bool.and_eq_true,Bool.not_eq_true',and_assoc] using hcandidate
  exact ⟨i,by simp only [round,hs,if_true,hi],hparts⟩

theorem round_failed (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D))
    (h : (round solve input).1=false) : round solve input=(false,input.2) := by
  by_cases hs : (selected solve input).1=true
  · have hh : (selected solve input).1=false := by simpa only [round,hs,if_true] using h
    rw [hs] at hh
    cases hh
  · simp [round,hs]

theorem round_mass_lt (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D))
    (h : (round solve input).1=true) :
    CrucialMaskMachine.mass (round solve input).2 < CrucialMaskMachine.mass input.2 := by
  obtain ⟨i,hi,henabled,_,_⟩ := round_changed solve input h
  rw [hi]
  exact CrucialMaskMachine.remove_mass_lt _ i.isLt
    (by simpa only [List.get_eq_getElem] using henabled)

theorem round_state_length (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :
    ((CrucialMaskMachine.encoding (D := D)).encode (round solve input).2).length=
      ((CrucialMaskMachine.encoding (D := D)).encode input.2).length := by
  cases h : (round solve input).1
  · rw [round_failed solve input h]
  · obtain ⟨i,hi,_,_,_⟩ := round_changed solve input h
    rw [hi]
    exact CrucialMaskMachine.remove_encoding_length _

theorem round_encoding_length (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :
    ((resultEncoding (D := D)).encode (round solve input)).length=
      ((CrucialMaskMachine.encoding (D := D)).encode input.2).length+2 := by
  rw [resultEncoding,ProductMachine.encoding_length,round_state_length]
  have hbool : ((finEncodingBoolBool).encode (round solve input).1).length=1 := by
    cases (round solve input).1 <;> rfl
  omega

theorem round_not_full (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D))
    (h : CrucialFibreCoverageMachine.full solve (input.1.1,CrucialMaskMachine.query (input.1.2,input.2))=false) :
    CrucialFibreCoverageMachine.full solve
      (input.1.1,CrucialMaskMachine.query (input.1.2,(round solve input).2))=false := by
  cases hf : (round solve input).1
  · rw [round_failed solve input hf]
    exact h
  · obtain ⟨i,hi,_,_,hbad⟩ := round_changed solve input hf
    rw [hi]
    exact hbad

theorem round_terminal (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D))
    (h : (round solve input).1=false) :
    ∀i : Fin input.2.length,(input.2.get i).1=true →
      CrucialMaskMachine.minimal (input.2,((input.2.get i).2,input.1.2.2.1))=true →
      CrucialFibreCoverageMachine.full solve (input.1.1,
        CrucialMaskMachine.query (input.1.2,trial (input.2.get i,(i.val,input))))=true := by
  have hs : (selected solve input).1=false := by
    unfold round at h
    split_ifs at h with hf
    · exact h
    · exact Bool.eq_false_iff.mpr hf
  have hall := (select_payload_false_iff (candidates solve input)).mp hs
  intro i henabled hminimal
  have hm : candidate solve (input.2.get i,(i.val,input))∈candidates solve input := by
    rw [candidates_ofFn]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have hc := hall _ hm
  apply Bool.eq_true_of_not_eq_false
  intro hfull
  simp only [candidate,henabled,hminimal,hfull,Bool.true_and,Bool.not_false] at hc
  cases hc

end ImpDichotomy.Complexity.CrucialRoundMachine
