import ImpDichotomy.Complexity.MachinePairPass
import ImpDichotomy.Complexity.MachineFold
import ImpDichotomy.Complexity.MachineNatEquality
import ImpDichotomy.Complexity.MachineConditional

/-! # Genuine polynomial-time pair-network stabilization

The sum of the actual finite subset cardinalities generates an explicit
fuel word. Simultaneous passes preserve the encoded network length even on
ragged arrays. A binary counter increments only when the pair mass changes.
-/

namespace ImpDichotomy.Complexity.PairPropagationMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev State := PairTableMachine.Matrix (D := D) × ℕ
def encoding := ProductMachine.encoding (PairTableMachine.encoding (D := D)) finEncodingNatBool

noncomputable def step (data : Unit × State (D := D)) : State (D := D) :=
  let next := PairPassMachine.pass data.2.1
  (next,if PairTableMachine.mass next=PairTableMachine.mass data.2.1 then data.2.2 else data.2.2+1)

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (encoding (D := D)))
      (encoding (D := D)) step := by
  have hs := productSecondTotalComputableInPolyTime (singletonEncoding Unit) (encoding (D := D))
  have hm := MachineComposition.comp hs (productFirstTotalComputableInPolyTime (PairTableMachine.encoding (D := D)) finEncodingNatBool)
  have hn := MachineComposition.comp hs (productSecondTotalComputableInPolyTime (PairTableMachine.encoding (D := D)) finEncodingNatBool)
  have hnext := MachineComposition.comp hm (PairPassMachine.computableInPolyTime (D := D))
  have hmassold := MachineComposition.comp hm (PairTableMachine.massComputableInPolyTime (D := D))
  have hmassnext := MachineComposition.comp hnext (PairTableMachine.massComputableInPolyTime (D := D))
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmassnext hmassold) natEqualityComputableInPolyTime
  have hsucc := MachineComposition.comp hn natSuccessorComputableInPolyTime
  have hcount := ConditionalMachine.branchComputableInPolyTime _ finEncodingNatBool ProductMachine.Symbol.separator heq hn hsucc
  simpa only [Function.comp_def,step,decide_eq_true_eq] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hnext hcount

theorem step_length (a : Unit) (state : State (D := D)) :
    ((encoding (D := D)).encode (step (a,state))).length≤((encoding (D := D)).encode state).length+1 := by
  have hp := PairPassMachine.pass_encoding_length state.1
  have hs := ListLengthMachine.successor_length state.2
  unfold step
  dsimp only
  split <;> simp only [encoding,ProductMachine.encoding_length,hp]
  · omega
  · change _+(encodeNat (state.2+1)).length+1≤_+(encodeNat state.2).length+1+1
    omega

theorem fold_length (xs : List Unit) (state : State (D := D)) :
    ((encoding (D := D)).encode (FoldMachine.fold step xs state)).length≤
      ((encoding (D := D)).encode state).length+xs.length := by
  induction xs generalizing state with
  | nil => simp
  | cons a xs ih =>
    have ht := ih (step (a,state))
    have hs := step_length a state
    rw [FoldMachine.fold_cons]
    simp only [List.length_cons]
    omega

theorem prefixSizeBound :
    FoldMachine.PrefixSizeBound (singletonEncoding Unit) (encoding (D := D)) step Polynomial.X := by
  intro xs state before after hxs
  have hf := fold_length before state
  have hb := FoldMachine.length_le_encodeList_length (singletonEncoding Unit) before
  have hp : (FoldMachine.encodeList (singletonEncoding Unit) before).length≤(FoldMachine.encodeList (singletonEncoding Unit) xs).length := by
    rw [hxs,FoldMachine.encodeList_append,List.length_append]
    omega
  simp only [Polynomial.eval_X,FoldMachine.inputEncoding,ProductMachine.encoding_length]
  change _≤(FoldMachine.encodeList (singletonEncoding Unit) xs).length+((encoding (D := D)).encode state).length+1
  omega

noncomputable def roundsComputableInPolyTime :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding (singletonEncoding Unit) (encoding (D := D)))
      (encoding (D := D)) (fun pair => FoldMachine.fold step pair.1 pair.2) :=
  foldComputableInPolyTime (singletonEncoding Unit) (encoding (D := D)) step stepComputableInPolyTime Polynomial.X prefixSizeBound

def setup (matrix : PairTableMachine.Matrix (D := D)) : List Unit × State (D := D) :=
  (PairTableMachine.massMarkers matrix,(matrix,0))

noncomputable def setupComputableInPolyTime :
    TM2ComputableInPolyTime (PairTableMachine.encoding (D := D))
      (FoldMachine.inputEncoding (singletonEncoding Unit) (encoding (D := D))) setup :=
  fanoutComputableInPolyTime FoldMachine.ListSymbol.separator (PairTableMachine.massMarkersComputableInPolyTime (D := D))
    (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator (idComputableInPolyTime (PairTableMachine.encoding (D := D)))
      (constantEncodedComputableInPolyTime (PairTableMachine.encoding (D := D)) finEncodingNatBool 0))

noncomputable def stabilize (matrix : PairTableMachine.Matrix (D := D)) : State (D := D) :=
  FoldMachine.fold step (setup matrix).1 (setup matrix).2

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (PairTableMachine.encoding (D := D)) (encoding (D := D)) stabilize :=
  MachineComposition.comp setupComputableInPolyTime roundsComputableInPolyTime

theorem sameMass_iff {n : ℕ} (R : CSP.PairNetwork (Fin n) D) :
    PairTableMachine.mass (PairTableMachine.canonical (CSP.pairFilter R))=PairTableMachine.mass (PairTableMachine.canonical R) ↔
      CSP.pairFilter R=R := by
  rw [PairTableMachine.mass_canonical,PairTableMachine.mass_canonical]
  constructor
  · intro hm
    by_contra h
    have hlt := CSP.pairMass_filter_lt R h
    omega
  · intro h
    rw [h]

theorem step_canonical {n : ℕ} (R : CSP.PairNetwork (Fin n) D) (count : ℕ) :
    step ((),(PairTableMachine.canonical R,count))=
      (PairTableMachine.canonical (CSP.pairFilter R),if CSP.pairFilter R=R then count else count+1) := by
  unfold step
  rw [PairPassMachine.pass_canonical]
  simp only [sameMass_iff]

theorem propagate_fixed {n : ℕ} (R : CSP.PairNetwork (Fin n) D)
    (h : CSP.pairFilter R=R) (fuel : ℕ) : CSP.propagatePairs fuel R=⟨R,0⟩ := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [CSP.propagatePairs,h,ite_true]

theorem fold_canonical {n : ℕ} (R : CSP.PairNetwork (Fin n) D) (count fuel : ℕ) :
    FoldMachine.fold step (List.replicate fuel ()) (PairTableMachine.canonical R,count)=
      (PairTableMachine.canonical (CSP.propagatePairs fuel R).network,count+(CSP.propagatePairs fuel R).changingPasses) := by
  induction fuel generalizing R count with
  | zero => simp only [List.replicate_zero,FoldMachine.fold_nil,CSP.propagatePairs,Nat.add_zero]
  | succ fuel ih =>
    rw [List.replicate_succ,FoldMachine.fold_cons,step_canonical]
    by_cases h : CSP.pairFilter R=R
    · rw [if_pos h,h,ih,propagate_fixed R h]
      simp only [CSP.propagatePairs,h,ite_true,Nat.add_zero]
    · rw [if_neg h,ih]
      simp only [CSP.propagatePairs,if_neg h]
      congr 1
      omega

theorem stabilize_canonical {n : ℕ} (R : CSP.PairNetwork (Fin n) D) :
    stabilize (PairTableMachine.canonical R)=
      (PairTableMachine.canonical (CSP.stabilizePairs R).network,(CSP.stabilizePairs R).steps) := by
  have hfuel : PairTableMachine.massMarkers (PairTableMachine.canonical R)=List.replicate (CSP.pairMass R) () := by
    have h := List.eq_replicate_of_mem (l := PairTableMachine.massMarkers (PairTableMachine.canonical R))
      (fun a _ => Subsingleton.elim a ())
    have hm : (PairTableMachine.massMarkers (PairTableMachine.canonical R)).length=CSP.pairMass R :=
      PairTableMachine.mass_canonical R
    rwa [hm] at h
  rw [stabilize,setup,hfuel,fold_canonical]
  simp only [Nat.zero_add,CSP.stabilizePairs]

theorem stabilize_spec {n : ℕ} (initial : CSP.PairNetwork (Fin n) D) :
    ∃R : CSP.PairNetwork (Fin n) D,∃steps : ℕ,
      stabilize (PairTableMachine.canonical initial)=(PairTableMachine.canonical R,steps) ∧
      CSP.pairFilter R=R ∧ (∀xy,R xy⊆initial xy) ∧
      (∀φ,CSP.PairRespects initial φ → CSP.PairRespects R φ) ∧ steps≤n^2*Fintype.card D^2 := by
  exact ⟨(CSP.stabilizePairs initial).network,(CSP.stabilizePairs initial).steps,stabilize_canonical initial,
    (CSP.stabilizePairs initial).fixed,(CSP.stabilizePairs initial).subset,(CSP.stabilizePairs initial).preserves,
    by simpa only [Fintype.card_fin] using CSP.stabilizePairs_steps_le initial⟩

end ImpDichotomy.Complexity.PairPropagationMachine
