import ImpDichotomy.Complexity.MachineFiniteFieldPins

/-! # Exact actual assignment output by finite-field Gaussian self-reduction -/

namespace ImpDichotomy.Complexity.FiniteFieldPinMachine

open Algorithm FiniteFieldRowMachine CSP.FiniteFieldColumnElimination
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

def pinEquation (pin : Fin n × F) : Equation F n :=
  (pin.2,fun i => if i=pin.1 then 1 else 0)

@[simp]
theorem holds_pinEquation (pin : Fin n × F) (x : Fin n → F) : Holds (pinEquation pin) x ↔ x pin.1=pin.2 := by
  simp [pinEquation,Holds]

theorem pinRow_canonical (pin : Fin n × F) :
    pinRow ((pin.1.val,pin.2),List.replicate n ())=canonical (pinEquation pin) := by
  rw [pinRow,unit,←List.ofFn_const n (),RationalRowMachine.mapFrom_ofFn]
  apply Prod.ext
  · rfl
  · apply congrArg List.ofFn
    funext i
    by_cases hi : i=pin.1
    · subst i
      simp only [unitEntry,Nat.zero_add,if_pos rfl,canonical,pinEquation]
    · have hv : i.val≠pin.1.val := fun h => hi (Fin.ext h)
      simp only [unitEntry,Nat.zero_add,if_neg hv,canonical,pinEquation,if_neg hi]

theorem pinnedSystem_canonical (pins : List (Fin n × F)) (rows : List (Equation F n)) :
    pinnedSystem (pins.map (fun pin => (pin.1.val,pin.2)),(List.replicate n (),rows.map canonical))=
      (List.replicate n (),(rows++pins.map pinEquation).map canonical) := by
  simp only [pinnedSystem,List.map_map,List.map_append,Function.comp_def]
  apply congrArg (fun rs => (List.replicate n (),rows.map canonical++rs))
  apply List.map_congr_left
  intro pin hpin
  exact pinRow_canonical pin

def solutionSet (rows : List (Equation F n)) : Set (Fin n → F) :=
  {x | ∀ r∈rows,Holds r x}

theorem oracle_canonical (pins : List (Fin n × F)) (rows : List (Equation F n)) :
    oracle (pins.map (fun pin => (pin.1.val,pin.2)),(List.replicate n (),rows.map canonical))=true ↔
      HasPinnedWitness (solutionSet rows) pins := by
  rw [oracle,pinnedSystem_canonical,solve_canonical]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,fun r hr => hx r (List.mem_append_left _ hr),?_⟩
    intro i a hpin
    exact (holds_pinEquation (i,a) x).mp (hx _ (List.mem_append_right _ (List.mem_map.mpr ⟨(i,a),hpin,rfl⟩)))
  · rintro ⟨x,hx,hpins⟩
    refine ⟨x,?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact hx r hr
    · obtain ⟨pin,hpin,rfl⟩:=List.mem_map.mp hr
      exact (holds_pinEquation pin x).mpr (hpins pin.1 pin.2 hpin)

theorem findSolution_none_iff (rows : List (Equation F n)) :
    NumberedWitnessMachine.decodeResult (0 : F) n (findSolution (List.replicate n (),rows.map canonical))=none ↔
      ¬ Satisfiable rows := by
  let context := (List.replicate n (),rows.map canonical)
  let typedOracle := fun pins : List (Fin n × F) => oracle (pins.map (fun pin => (pin.1.val,pin.2)),context)
  exact NumberedWitnessMachine.run_none_iff alphabet alphabet_complete 0 oracle n context typedOracle (fun _ => rfl)
    (solutionSet rows) (fun pins => oracle_canonical pins rows)

theorem findSolution_sound (rows : List (Equation F n)) (x : Fin n → F)
    (h : NumberedWitnessMachine.decodeResult (0 : F) n (findSolution (List.replicate n (),rows.map canonical))=some x) :
    ∀ r∈rows,Holds r x := by
  let context := (List.replicate n (),rows.map canonical)
  let typedOracle := fun pins : List (Fin n × F) => oracle (pins.map (fun pin => (pin.1.val,pin.2)),context)
  exact NumberedWitnessMachine.run_sound alphabet alphabet_complete 0 oracle n context typedOracle (fun _ => rfl)
    (solutionSet rows) (fun pins => oracle_canonical pins rows) x h

theorem findSolution_eq_true_iff (rows : List (Equation F n)) :
    (findSolution (List.replicate n (),rows.map canonical)).1=true ↔ Satisfiable rows := by
  have hn:=findSolution_none_iff rows
  cases hf : (findSolution (List.replicate n (),rows.map canonical)).1
  · have hnone : NumberedWitnessMachine.decodeResult (0 : F) n
        (findSolution (List.replicate n (),rows.map canonical))=none := by
      simp only [NumberedWitnessMachine.decodeResult,hf,Bool.false_eq_true,if_false]
    exact iff_of_false (by simp) (hn.mp hnone)
  · have hsome : NumberedWitnessMachine.decodeResult (0 : F) n
        (findSolution (List.replicate n (),rows.map canonical))≠none := by
      simp only [NumberedWitnessMachine.decodeResult,hf,if_true]
      exact fun h => Option.noConfusion h
    have hs : Satisfiable rows := by
      by_contra h
      exact hsome (hn.mpr h)
    exact iff_of_true rfl hs

theorem findSolution_spec (rows : List (Equation F n))
    (h : (findSolution (List.replicate n (),rows.map canonical)).1=true) :
    ∃ x : Fin n → F, (∀ r∈rows,Holds r x) ∧
      findSolution (List.replicate n (),rows.map canonical)=(true,List.ofFn x) := by
  let answer:=findSolution (List.replicate n (),rows.map canonical)
  let x:=NumberedWitnessMachine.arrayAssignment (0 : F) answer.2 (n := n)
  have hd : NumberedWitnessMachine.decodeResult (0 : F) n answer=some x := by
    simp only [NumberedWitnessMachine.decodeResult,h,if_true,x,answer]
  exact ⟨x,findSolution_sound rows x hd,
    NumberedWitnessMachine.ofFn_of_decodeResult_some 0 n answer (by simpa using findSolution_length (List.replicate n (),rows.map canonical)) x hd⟩

end ImpDichotomy.Complexity.FiniteFieldPinMachine
