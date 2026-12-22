import ImpDichotomy.Complexity.MachinePartitionUpdates
import ImpDichotomy.CSP.PartitionPropagation

/-! # Exact source semantics for labelled partition updates -/

namespace ImpDichotomy.Complexity.PartitionUpdateMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {n k t : ℕ} {domains : CSP.Domains (Fin n) D}

def eraseEdge (e : CSP.PartitionEdge domains) : Edge (D := D) := ((e.source.val,e.target.val),e.relation)
def eraseState (s : CSP.PartitionState domains t) (htk : t≤k) : State (D := D) (k := k) :=
  List.ofFn (fun x => (s x).map (fun F => FinitePartitionMachine.pad F htk))
def eraseUpdate {s : CSP.PartitionState domains t} (u : CSP.PartitionUpdate s) (htk : t≤k) : Update (D := D) (k := k) :=
  (u.target.val,some (FinitePartitionMachine.pad u.partition htk))

omit [Fintype D] [DecidableEq D] in
theorem lookup_erase (s : CSP.PartitionState domains t) (htk : t≤k) (x : Fin n) :
    lookup (x.val,eraseState s htk)=(s x).map (fun F => FinitePartitionMachine.pad F htk) := by
  simp only [lookup,eraseState,List.getElem?_ofFn,dif_pos x.isLt,Option.getD_some]

def optional (u : Update (D := D) (k := k)) : Option (ℕ × Code (D := D) (k := k)) := u.2.map (fun F => (u.1,F))

omit [Fintype D] [DecidableEq D] in
theorem optional_some_iff (u : Update (D := D) (k := k)) (x : ℕ) (F : Code (D := D) (k := k)) :
    optional u=some (x,F) ↔ u=(x,some F) := by
  rcases u with ⟨y,part⟩
  cases part <;> simp [optional]

omit [Fintype D] [DecidableEq D] in
theorem optional_none_iff (u : Update (D := D) (k := k)) : optional u=none ↔ u.2=none := by
  simp only [optional,Option.map_eq_none_iff]

theorem candidate_canonical (e : CSP.PartitionEdge domains) (s : CSP.PartitionState domains t) (htk : t≤k) :
    optional (candidate (eraseEdge e,eraseState s htk))=
      (CSP.edgePartitionUpdate e s).map (fun u => (u.target.val,FinitePartitionMachine.pad u.partition htk)) := by
  unfold candidate
  rw [show (eraseEdge e).1.1=e.source.val from rfl,show (eraseEdge e).1.2=e.target.val from rfl,
    lookup_erase,lookup_erase]
  change optional (e.target.val,transfer ((s e.source).map _,((s e.target).map _,e.relation)))=_
  cases hs : s e.source with
  | none => simp [CSP.edgePartitionUpdate,hs,transfer,optional]
  | some F =>
    cases ht : s e.target with
    | some G => simp [CSP.edgePartitionUpdate,hs,ht,transfer,optional]
    | none =>
      cases hc : CSP.partitionImagesDisjointCheck F e.relation <;>
        simp [CSP.edgePartitionUpdate,hs,ht,CSP.PartitionEdge.check,transfer,optional,
          FinitePartitionMachine.check_pad,hc,CSP.PartitionEdge.transfer,FinitePartitionMachine.pad_push]

omit [Fintype D] in
theorem first_cons (e : Edge (D := D)) (edges : List (Edge (D := D))) (state : State (D := D) (k := k)) :
    first (e::edges,state)=if (candidate (e,state)).2.isSome then candidate (e,state) else first (edges,state) := by
  simp only [first,List.map_cons,FindFirstMachine.select]
  split <;> rfl

theorem first_canonical (edges : List (CSP.PartitionEdge domains)) (s : CSP.PartitionState domains t) (htk : t≤k) :
    first (edges.map eraseEdge,eraseState s htk)=
      match CSP.findPartitionUpdate edges s with | none => (0,none) | some u => eraseUpdate u htk := by
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    rw [List.map_cons,first_cons]
    have hc:=candidate_canonical e s htk
    cases hu : CSP.edgePartitionUpdate e s with
    | none =>
      rw [hu,Option.map_none,optional_none_iff] at hc
      simp only [hc,Option.isSome_none,Bool.false_eq_true,if_false,CSP.findPartitionUpdate,hu]
      exact ih
    | some u =>
      rw [hu,Option.map_some,optional_some_iff] at hc
      rw [hc]
      simp only [Option.isSome_some,if_true,CSP.findPartitionUpdate,hu,eraseUpdate]

theorem apply_erase {s : CSP.PartitionState domains t} (u : CSP.PartitionUpdate s) (htk : t≤k) :
    apply (eraseState s htk,eraseUpdate u htk)=eraseState (CSP.applyPartitionUpdate u) htk := by
  rw [apply,eraseState,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext x
  by_cases hx : x=u.target
  · subst x
    simp only [entry,eraseUpdate,Nat.zero_add,true_and,Option.isSome_some,if_true,
      CSP.applyPartitionUpdate_target,Option.map_some]
  · have hv : x.val≠u.target.val := fun he => hx (Fin.ext he)
    simp only [entry,eraseUpdate,Nat.zero_add,hv,false_and,if_false,CSP.applyPartitionUpdate_other u hx]

theorem apply_none (state : State (D := D) (k := k)) (x : ℕ) : apply (state,(x,none))=state := by
  have h:=RationalRowMachine.mapFrom_ofFn entry (x,none) 0 state.length state.get
  rw [List.ofFn_get] at h
  rw [apply,h]
  simp only [entry,Option.isSome_none,Bool.false_eq_true,and_false,if_false]
  exact List.ofFn_get state

end ImpDichotomy.Complexity.PartitionUpdateMachine
