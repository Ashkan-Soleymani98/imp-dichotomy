import ImpDichotomy.Complexity.LinearEquationFeasibility

/-! # Every emitted equation has a prime modulus and declared bounded columns -/

namespace ImpDichotomy.Complexity.IndexedPrimeEquationMachine

open Algebra CSP.HeterogeneousAffine CSP.PrimeAffine

def ValidRecipe (width arity : ℕ) (e : EquationRecipe) : Prop :=
  e.1.Prime ∧ e.2.1<e.1 ∧ ∀ t∈e.2.2,t.1.1<arity ∧ t.1.2<width ∧ t.2<e.1

def ValidEquation (columns : List ℕ) (e : Equation) : Prop :=
  e.1.Prime ∧ e.2.1<e.1 ∧ ∀ t∈e.2.2,t.1∈columns ∧ t.2<e.1

theorem encodeEquation_valid {r k : ℕ} {A : Fin r → Type} {w : ∀ i,(Fin k → A i) → A i}
    (W : ∀ i,LinearWitness (w i)) (width : ℕ) (hdim : ∀ i,(W i).dimension≤width)
    (e : MixedEquation (prime W)) : ValidRecipe width r (encodeEquation W e) := by
  classical
  cases e with
  | none =>
    change ValidRecipe width r (2,(1,[]))
    exact ⟨by decide,by decide,by simp⟩
  | some e =>
    rcases e with ⟨i,c,b⟩
    letI : NeZero (prime W i) := ⟨(prime_isPrime W i).ne_zero⟩
    refine ⟨prime_isPrime W i,b.val_lt,?_⟩
    intro t ht
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp ht
    exact ⟨((coordinateEquiv W).symm j).1.isLt,
      ((coordinateEquiv W).symm j).2.isLt.trans_le (hdim _),(c j).val_lt⟩

theorem encodeCatalogue_valid {r k : ℕ} {A : Fin r → Type} {w : ∀ i,(Fin k → A i) → A i}
    (W : ∀ i,LinearWitness (w i)) (width : ℕ) (hdim : ∀ i,(W i).dimension≤width)
    (T : Set (∀ i,A i)) (e : EquationRecipe) (he : e∈encodeCatalogue W T) : ValidRecipe width r e := by
  obtain ⟨eq,_,rfl⟩:=List.mem_map.mp he
  exact encodeEquation_valid W width hdim eq

theorem equation_valid (width : ℕ) (declarations scope : List ℕ) (r : EquationRecipe)
    (hscope : ∀ x∈scope,x∈declarations) (hr : ValidRecipe width scope.length r) :
    ValidEquation (declarations.flatMap (columns width)) (equation width (r,scope)) := by
  refine ⟨hr.1,hr.2.1,?_⟩
  intro t ht
  obtain ⟨source,hsource,rfl⟩:=List.mem_map.mp ht
  obtain ⟨hpos,hcoord,hcoeff⟩:=hr.2.2 source hsource
  have hx : scope[source.1.1]?.getD 0∈declarations := by
    rw [List.getElem?_eq_getElem hpos,Option.getD_some]
    exact hscope _ (List.getElem_mem hpos)
  exact ⟨List.mem_flatMap.mpr ⟨_,hx,mem_columns hcoord⟩,hcoeff⟩

theorem write_valid (width : ℕ) (data : Input)
    (hdata : ∀ c∈data.2,(∀ x∈c.1,x∈data.1) ∧ ∀ r∈c.2,ValidRecipe width c.1.length r) :
    ∀ e∈(write width data).2,ValidEquation (write width data).1 e := by
  intro e he
  obtain ⟨c,hc,he⟩:=List.mem_flatMap.mp he
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp he
  exact equation_valid width data.1 c.1 r (hdata c hc).1 ((hdata c hc).2 r hr)

end ImpDichotomy.Complexity.IndexedPrimeEquationMachine

namespace ImpDichotomy.Complexity.LinearEquationDictionary

open Algorithm Algebra CSP LinearKernelWitnessCatalogue IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

private theorem related_source {A B : Type} {rel : A → B → Prop} {as : List A} {bs : List B}
    (h : List.Forall₂ rel as bs) {b : B} (hb : b∈bs) : ∃ a∈as,rel a b := by
  induction h with
  | nil => simp at hb
  | @cons a b as bs hab h ih =>
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨a,by simp,hab⟩
    · obtain ⟨a',ha',hr⟩:=ih hb
      exact ⟨a',by simp [ha'],hr⟩

theorem recipes_valid (w : (Fin m → D) → D) (hm : 2 ≤ m) (T : GoodTemplate w R)
    (e : EquationRecipe) (he : e∈recipes w hm T) : ValidRecipe (blockWidth w hm) T.1.val e :=
  encodeCatalogue_valid (fun i => witness w hm (T.2.1 i)) (blockWidth w hm)
    (fun i => dimension_le_blockWidth w hm (T.2.1 i)) _ e he

theorem output_valid (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    ∀ e∈(LinearEquationTemplateMachine.write w (dictionary (R := R) w hm) (blockWidth w hm) raw).2.2,
      ValidEquation (LinearEquationTemplateMachine.write w (dictionary (R := R) w hm) (blockWidth w hm) raw).2.1 e := by
  apply write_valid
  intro c hc
  obtain ⟨rc,hrc,rfl⟩:=List.mem_map.mp hc
  have hfind : ∃ source∈P.constraints,ScopedTableMachine.Represents source rc := related_source hraw.2.2 hrc
  obtain ⟨source,hs,hrep⟩:=hfind
  let hlocal : ∀ x∈source.scope,(P.domains x).Nonempty := fun x hx => hne x (P.scopes_subset source hs hx)
  change (∀ x∈rc.1,x∈raw.1) ∧ ∀ e∈dictionary w hm (LinearEquationTemplateMachine.templates w (rc,raw.2.1)),
    ValidRecipe (blockWidth w hm) rc.1.length e
  rw [hraw.2.1,templates_represents w P.domains source (hbound source hs) hclosed hlocal rc hrep,dictionary_code]
  constructor
  · intro x hx
    rw [hrep.1] at hx
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp hx
    rw [hraw.1]
    exact List.mem_map.mpr ⟨⟨y.val,P.scopes_subset source hs y.property⟩,finiteScopeEnumeration_complete _ _,rfl⟩
  · intro e he
    have hv:=recipes_valid w hm (sourceTemplate w P.domains source (hbound source hs) hclosed hlocal) e he
    simpa only [hrep.1,ScopedTableMachine.scopeData,List.length_map,finiteScopeEnumeration_length,sourceTemplate] using hv

end ImpDichotomy.Complexity.LinearEquationDictionary
