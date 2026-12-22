import ImpDichotomy.Complexity.MachineLocalWeakening
import ImpDichotomy.Complexity.RelationPaletteCorrectness

/-! # Exact recognition of the local table and current-domain profile -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

theorem keyMatches_eq_true (data : Data D R)
    (input : ScopedTableMachine.ConstraintData (D := D)×List (Finset D)) :
    keyMatches (data,input)=true ↔
      RelationPaletteMachine.tableMatches (⟨data.1,data.2.2⟩,input.1)=true ∧
      profile input=List.ofFn data.2.1 := by
  simp only [keyMatches,Bool.and_eq_true,decide_eq_true_eq]

theorem keyMatches_unique (input : ScopedTableMachine.ConstraintData (D := D)×List (Finset D))
    (data other : Data D R) (hdata : keyMatches (data,input)=true)
    (hother : keyMatches (other,input)=true) : data=other := by
  obtain ⟨hp,hprofile⟩ := (keyMatches_eq_true data input).mp hdata
  obtain ⟨hq,hotherprofile⟩ := (keyMatches_eq_true other input).mp hother
  have hpalette := RelationPaletteMachine.tableMatches_unique input.1 _ _ hp hq
  rcases data with ⟨r,S,T⟩
  rcases other with ⟨s,U,V⟩
  have hrs : r=s := congrArg Sigma.fst hpalette
  subst s
  have hTV : T=V := by simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using hpalette
  have hSU : S=U := List.ofFn_injective (hprofile.symm.trans hotherprofile)
  cases hTV
  cases hSU
  rfl

private theorem select_unique (input : ScopedTableMachine.ConstraintData (D := D)×List (Finset D))
    (data : Data D R) (hdata : keyMatches (data,input)=true) (xs : List (Data D R)) (hmem : data∈xs) :
    (FindFirstMachine.select Prod.fst (false,fallback) (xs.map (fun other => candidate (other,input)))).2.2=data := by
  induction xs with
  | nil => simp only [List.not_mem_nil] at hmem
  | cons other xs ih =>
    by_cases ho : keyMatches (other,input)=true
    · simp only [List.map_cons,FindFirstMachine.select,candidate,ho,if_true]
      exact keyMatches_unique input other data ho hdata
    · have hof : keyMatches (other,input)=false := Bool.eq_false_iff.mpr ho
      have hmxs : data∈xs := by
        rcases List.mem_cons.mp hmem with heq|hxs
        · exact False.elim (ho (heq ▸ hdata))
        · exact hxs
      simpa only [List.map_cons,FindFirstMachine.select,candidate,hof,Bool.false_eq_true,if_false] using ih hmxs

theorem classify_of_keyMatches (input : ScopedTableMachine.ConstraintData (D := D)×List (Finset D))
    (data : Data D R) (hdata : keyMatches (data,input)=true) : classify input=data :=
  select_unique input data hdata _ (Finset.mem_toList.mpr (Finset.mem_univ _))

def template (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card≤R)
    (domains : CSP.Domains (Fin n) D) : Data D R :=
  ⟨⟨c.scope.card,by omega⟩,
    (fun i => domains ((finiteScopeIndex c.scope).symm i).val,
      (RelationPaletteMachine.template c hc).2)⟩

theorem profile_represents (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card≤R)
    (domains : CSP.Domains (Fin n) D) (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) :
    profile (raw,List.ofFn domains)=List.ofFn (template c hc domains).2.1 := by
  simp only [profile,hraw.1,ScopedTableMachine.scopeData,List.map_map,Function.comp_def,
    DomainTableMachine.lookup_ofFn]
  exact (RelationPaletteMachine.tupleData_eq_ofFn c.scope (fun i => domains i.val)).symm

theorem keyMatches_template (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card≤R)
    (domains : CSP.Domains (Fin n) D) (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) :
    keyMatches (template c hc domains,(raw,List.ofFn domains))=true := by
  apply (keyMatches_eq_true _ _).mpr
  exact ⟨RelationPaletteMachine.tableMatches_template c hc raw hraw,profile_represents c hc domains raw hraw⟩

theorem classify_represents (c : CSP.ScopedConstraint (Fin n) D) (hc : c.scope.card≤R)
    (domains : CSP.Domains (Fin n) D) (raw : ScopedTableMachine.ConstraintData (D := D))
    (hraw : ScopedTableMachine.Represents c raw) :
    classify (raw,List.ofFn domains)=template c hc domains :=
  classify_of_keyMatches _ _ (keyMatches_template c hc domains raw hraw)

end ImpDichotomy.Complexity.LocalWeakeningMachine
