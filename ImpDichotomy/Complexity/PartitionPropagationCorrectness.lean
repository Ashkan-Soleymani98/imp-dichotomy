import ImpDichotomy.Complexity.MachinePartitionPropagation

/-! # Literal agreement with the source partition-growth loop -/

namespace ImpDichotomy.Complexity.PartitionPropagationMachine

open PartitionUpdateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {n k t : ℕ} {domains : CSP.Domains (Fin n) D}

theorem step_canonical (edges : List (CSP.PartitionEdge domains)) (s : CSP.PartitionState domains t)
    (htk : t≤k) (count : ℕ) :
    step ((),(edges.map eraseEdge,(eraseState s htk,count)))=
      match CSP.findPartitionUpdate edges s with
      | none => (edges.map eraseEdge,(eraseState s htk,count))
      | some u => (edges.map eraseEdge,(eraseState (CSP.applyPartitionUpdate u) htk,count+1)) := by
  rw [step,first_canonical]
  cases hu : CSP.findPartitionUpdate edges s with
  | none => simp only [apply_none,Option.isSome_none,Bool.false_eq_true,if_false]
  | some u =>
    rw [apply_erase]
    simp only [eraseUpdate,Option.isSome_some,if_true]

theorem propagate_fixed (edges : List (CSP.PartitionEdge domains)) (s : CSP.PartitionState domains t)
    (h : CSP.findPartitionUpdate edges s=none) (fuel : ℕ) : CSP.propagatePartitionState edges fuel s=⟨s,0⟩ := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [CSP.propagatePartitionState,h]

theorem fold_canonical (edges : List (CSP.PartitionEdge domains)) (s : CSP.PartitionState domains t)
    (htk : t≤k) (count fuel : ℕ) :
    FoldMachine.fold step (List.replicate fuel ()) (edges.map eraseEdge,(eraseState s htk,count))=
      (edges.map eraseEdge,(eraseState (CSP.propagatePartitionState edges fuel s).state htk,
        count+(CSP.propagatePartitionState edges fuel s).additions)) := by
  induction fuel generalizing s count with
  | zero => simp only [List.replicate_zero,FoldMachine.fold_nil,CSP.propagatePartitionState,Nat.add_zero]
  | succ fuel ih =>
    rw [List.replicate_succ,FoldMachine.fold_cons,step_canonical]
    cases hu : CSP.findPartitionUpdate edges s with
    | none =>
      rw [ih,propagate_fixed edges s hu]
      simp only [CSP.propagatePartitionState,hu,Nat.add_zero]
    | some u =>
      rw [ih]
      simp only [CSP.propagatePartitionState,hu]
      congr 2
      omega

theorem noneMarkers_length (s : CSP.PartitionState domains t) (htk : t≤k) :
    (noneMarkers (eraseState s htk)).length=(CSP.unpartitioned s).card := by
  simp only [noneMarkers,eraseState,List.length_flatMap,List.map_ofFn,Function.comp_def,List.sum_ofFn,
    CSP.unpartitioned,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases s x <;> simp

theorem stabilize_canonical (edges : List (CSP.PartitionEdge domains)) (s : CSP.PartitionState domains t) (htk : t≤k) :
    stabilize (edges.map eraseEdge,eraseState s htk)=
      (eraseState (CSP.stabilizePartitions edges s).state htk,(CSP.stabilizePartitions edges s).additions) := by
  have hfuel : noneMarkers (eraseState s htk)=List.replicate (CSP.unpartitioned s).card () := by
    have h:=List.eq_replicate_of_mem (l := noneMarkers (eraseState s htk)) (fun a _ => Subsingleton.elim a ())
    rwa [noneMarkers_length] at h
  rw [stabilize,setup,hfuel,fold_canonical]
  simp only [Nat.zero_add,CSP.stabilizePartitions]

theorem stabilize_spec (edges : List (CSP.PartitionEdge domains)) (s : CSP.PartitionState domains t) (htk : t≤k) :
    ∃s' : CSP.PartitionState domains t,∃additions : ℕ,
      stabilize (edges.map eraseEdge,eraseState s htk)=(eraseState s' htk,additions) ∧
      s.Extends s' ∧ CSP.findPartitionUpdate edges s'=none ∧ additions≤n := by
  exact ⟨(CSP.stabilizePartitions edges s).state,(CSP.stabilizePartitions edges s).additions,stabilize_canonical edges s htk,
    CSP.propagatePartitionState_extends _ _ _,CSP.stabilizePartitions_saturated edges s,
    by simpa only [Fintype.card_fin] using CSP.stabilizePartitions_additions_le edges s⟩

end ImpDichotomy.Complexity.PartitionPropagationMachine
