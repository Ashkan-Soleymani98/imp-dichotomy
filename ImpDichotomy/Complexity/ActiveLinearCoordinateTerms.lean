import ImpDichotomy.Complexity.ActiveLinearCoordinateBounds

/-! # Every equation term refers to an active coordinate of its own prime -/

namespace ImpDichotomy.Complexity.ActiveLinearCoordinateMachine

open Algorithm Algebra LinearKernelWitnessCatalogue LinearEquationDictionary IndexedPrimeEquationMachine CSP.HeterogeneousAffine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem recipe_coordinate (w : (Fin m → D) → D) (hm : 2 ≤ m) (T : GoodTemplate w R)
    (r : EquationRecipe) (hr : r∈recipes w hm T) (t : TermRecipe) (ht : t∈r.2.2) :
    ∃ i : Fin T.1.val,∃ j : Fin (witness w hm (T.2.1 i)).dimension,
      t.1.1=i.val ∧ t.1.2=j.val ∧ (witness w hm (T.2.1 i)).prime j=r.1 := by
  classical
  obtain ⟨e,_,rfl⟩:=List.mem_map.mp hr
  cases e with
  | none => simp only [encodeEquation,falseRecipe,List.not_mem_nil] at ht
  | some e =>
    rcases e with ⟨a,c,b⟩
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp ht
    let W:=fun i => witness w hm (T.2.1 i)
    exact ⟨((coordinateEquiv W).symm j).1,((coordinateEquiv W).symm j).2,rfl,rfl,
      (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2⟩

theorem constraint_active_refs (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (c : CSP.ScopedConstraint (Fin n) D) (hcP : c∈P.constraints) (hc : c.scope.card≤R)
    (rc : ScopedTableMachine.ConstraintData (D := D)) (hrep : ScopedTableMachine.Represents c rc)
    (e : Equation) (he : e∈constraint (blockWidth w hm)
      (LinearEquationTemplateMachine.prepareConstraint w (dictionary (R := R) w hm) (rc,raw.2.1)))
    (t : SparseTerm) (ht : t∈e.2.2) : t.1∈columns w hm e.1 raw := by
  let hlocal : ∀ x∈c.scope,(P.domains x).Nonempty := fun x hx => hne x (P.scopes_subset c hcP hx)
  let T:=sourceTemplate w P.domains c hc hclosed hlocal
  have hprep : LinearEquationTemplateMachine.prepareConstraint w (dictionary (R := R) w hm) (rc,raw.2.1)=
      (ScopedTableMachine.scopeData c.scope,recipes w hm T) := by
    rw [LinearEquationTemplateMachine.prepareConstraint,hraw.2.1,
      templates_represents w P.domains c hc hclosed hlocal rc hrep,dictionary_code,hrep.1]
  rw [hprep] at he
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp he
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
  obtain ⟨i,j,hpos,hcoord,hprime⟩:=recipe_coordinate w hm T r hr u hu
  let scope : Fin c.scope.card → ℕ:=fun i => ((finiteScopeIndex c.scope).symm i).val.val
  have hscope : List.ofFn scope=ScopedTableMachine.scopeData c.scope :=
    RelationPaletteMachine.tupleData_eq_ofFn c.scope (fun x => x.val.val)
  have hi : i.val<c.scope.card := i.isLt
  change (ScopedTableMachine.scopeData c.scope)[u.1.1]?.getD 0*blockWidth w hm+u.1.2∈columns w hm r.1 raw
  rw [hpos,hcoord,←hscope,List.getElem?_ofFn,dif_pos hi,Option.getD_some]
  exact column_mem_represents w hm r.1 P raw hraw ((finiteScopeIndex c.scope).symm i).val
    (P.scopes_subset c hcP ((finiteScopeIndex c.scope).symm i).property) (T.2.1 i) rfl j hprime

private theorem related_source {A B : Type} {rel : A → B → Prop} {as : List A} {bs : List B}
    (h : List.Forall₂ rel as bs) {b : B} (hb : b∈bs) : ∃ a∈as,rel a b := by
  induction h with
  | nil => simp at hb
  | @cons a b as bs hab h ih =>
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨a,by simp,hab⟩
    · obtain ⟨a',ha',hr⟩:=ih hb
      exact ⟨a',by simp [ha'],hr⟩

theorem program_active_refs (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (e : Equation) (he : e∈(program w hm R raw).2.2) (t : SparseTerm) (ht : t∈e.2.2) :
    t.1∈columns w hm e.1 raw := by
  simp only [program,LinearEquationTemplateMachine.write,IndexedPrimeEquationMachine.write,
    LinearEquationTemplateMachine.prepare,List.flatMap_map] at he
  obtain ⟨rc,hrc,he⟩:=List.mem_flatMap.mp he
  obtain ⟨c,hc,hrep⟩:=related_source hraw.2.2 hrc
  exact constraint_active_refs w hm P hclosed hne raw hraw c hc (hbound c hc) rc hrep e he t ht

end ImpDichotomy.Complexity.ActiveLinearCoordinateMachine
