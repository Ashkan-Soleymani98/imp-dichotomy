import ImpDichotomy.Complexity.MachineLinkedDomainPropagation
import ImpDichotomy.CSP.ValueComponentPropagation

/-! # The actual stack program computes the exact finite value-reachability closure -/

namespace ImpDichotomy.Complexity.LinkedDomainPropagationMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def eraseEdge (e : CSP.ValueComponentPropagation.Edge (Fin n) D) : Edge (D := D) :=
  ((e.1.1.val,e.1.2.val),e.2)

theorem candidate_ofFn (e : CSP.ValueComponentPropagation.Edge (Fin n) D) (S : Fin n→Finset D) :
    candidate (eraseEdge e,List.ofFn S)=
      (CSP.ValueComponentPropagation.eligible e S,(e.1.2.val,S e.1.2∪CSP.ValueComponentPropagation.valueImage (S e.1.1) e.2)) := by
  simp only [candidate,eraseEdge,DomainTableMachine.lookup_ofFn,List.getElem?_ofFn,
    dif_pos e.1.2.isLt,calculation]
  simp only [CSP.ValueComponentPropagation.eligible,CSP.ValueComponentPropagation.valueImage,image,ne_eq,Finset.union_eq_left]

theorem first_ofFn (edges : List (CSP.ValueComponentPropagation.Edge (Fin n) D)) (S : Fin n→Finset D) :
    first (edges.map eraseEdge,List.ofFn S)=
      match edges.find? (fun e => CSP.ValueComponentPropagation.eligible e S) with
      | none => (false,(0,∅))
      | some e => (true,(e.1.2.val,S e.1.2∪CSP.ValueComponentPropagation.valueImage (S e.1.1) e.2)) := by
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    cases he : CSP.ValueComponentPropagation.eligible e S
    · simpa only [first,List.map_cons,FindFirstMachine.select,candidate_ofFn,he,
        Bool.false_eq_true,if_false,List.find?_cons] using ih
    · simp only [first,List.map_cons,FindFirstMachine.select,candidate_ofFn,he,
        if_true,List.find?_cons]

theorem domains_update_ofFn (S : Fin n→Finset D) (x : Fin n) (T : Finset D) :
    ScopedDomainUpdateMachine.domains (List.ofFn S,(x.val,T))=
      List.ofFn (fun y => if y=x then T else S y) := by
  rw [ScopedDomainUpdateMachine.domains,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext y
  by_cases hy : y=x
  · subst y
    simp only [ScopedDomainUpdateMachine.entry,Nat.zero_add,if_true]
  · have hv : y.val≠x.val := fun h => hy (Fin.ext h)
    simp only [ScopedDomainUpdateMachine.entry,Nat.zero_add,hv,hy,if_false]

theorem step_ofFn (edges : List (CSP.ValueComponentPropagation.Edge (Fin n) D)) (S : Fin n→Finset D) :
    step ((),(edges.map eraseEdge,List.ofFn S))=
      (edges.map eraseEdge,List.ofFn (CSP.ValueComponentPropagation.advance edges S)) := by
  dsimp only [step]
  rw [first_ofFn]
  cases hf : edges.find? (fun e => CSP.ValueComponentPropagation.eligible e S) with
  | none => simp only [hf,applySelected,Bool.false_eq_true,if_false,CSP.ValueComponentPropagation.advance]
  | some e =>
    simp only [hf,applySelected,if_true,CSP.ValueComponentPropagation.advance]
    rw [domains_update_ofFn]
    congr 2
    funext x
    by_cases hx : x=e.1.2
    · subst x
      simp only [CSP.ValueComponentPropagation.grow,if_true]
    · simp only [CSP.ValueComponentPropagation.grow,hx,if_false]

theorem fold_ofFn (edges : List (CSP.ValueComponentPropagation.Edge (Fin n) D)) (S : Fin n→Finset D) (fuel : ℕ) :
    FoldMachine.fold step (List.replicate fuel ()) (edges.map eraseEdge,List.ofFn S)=
      (edges.map eraseEdge,List.ofFn (CSP.ValueComponentPropagation.run edges fuel S)) := by
  induction fuel generalizing S with
  | zero => rfl
  | succ fuel ih =>
    rw [List.replicate_succ,FoldMachine.fold_cons,step_ofFn,ih]
    rfl

theorem fuel_length (domains : List (Finset D)) :
    (fuel domains).length=1+domains.length*Fintype.card D := by
  have htail (xs : List (Finset D)) :
      (xs.flatMap (fun _ => List.replicate (Fintype.card D) ())).length=xs.length*Fintype.card D := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.flatMap_cons,List.length_append,List.length_replicate,ih,
        List.length_cons,Nat.succ_mul]; omega
  simp only [fuel,List.length_append,List.length_cons,List.length_nil,htail]

theorem fuel_eq_replicate (domains : List (Finset D)) :
    fuel domains=List.replicate (1+domains.length*Fintype.card D) () := by
  apply List.ext_getElem (by simp only [fuel_length,List.length_replicate])
  intro i hi hj
  exact Subsingleton.elim _ _

theorem stabilize_ofFn (edges : List (CSP.ValueComponentPropagation.Edge (Fin n) D)) (S : Fin n→Finset D) :
    stabilize (edges.map eraseEdge,List.ofFn S)=
      List.ofFn (CSP.ValueComponentPropagation.reachableSets edges S) := by
  rw [stabilize,fuel_eq_replicate,List.length_ofFn,fold_ofFn]
  apply congrArg List.ofFn
  apply CSP.ValueComponentPropagation.run_eq_reachableSets
  simp only [Fintype.card_fin]
  omega

end ImpDichotomy.Complexity.LinkedDomainPropagationMachine
