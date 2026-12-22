import ImpDichotomy.CSP.ValueComponentPropagation

/-! # Exact original constraint-path components from finite value edges -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def valueEdges (P : ScopedInstance (Fin n) D) : List (ValueComponentPropagation.Edge (Fin n) D) :=
  P.constraints.attach.flatMap (fun c => (finiteScopeEnumeration c.val.scope).flatMap (fun x =>
    (finiteScopeEnumeration c.val.scope).map (fun y => ((x.val,y.val),c.val.binaryProjection P.domains x y))))

theorem mem_valueEdges (P : ScopedInstance (Fin n) D) (e : ValueComponentPropagation.Edge (Fin n) D) :
    e∈P.valueEdges ↔ ∃(c : ScopedConstraint (Fin n) D) (_hc : c∈P.constraints) (x y : c.scope),
      e=((x.val,y.val),c.binaryProjection P.domains x y) := by
  constructor
  · intro he
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp he
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hc
    obtain ⟨y,_,hy⟩ := List.mem_map.mp hx
    exact ⟨c.val,c.property,x,y,hy.symm⟩
  · rintro ⟨c,hc,x,y,rfl⟩
    exact List.mem_flatMap.mpr ⟨⟨c,hc⟩,List.mem_attach _ _,List.mem_flatMap.mpr
      ⟨x,finiteScopeEnumeration_complete _ x,List.mem_map.mpr ⟨y,finiteScopeEnumeration_complete _ y,rfl⟩⟩⟩

def componentSeed (root : Fin n) (a : D) : Fin n→Finset D :=
  fun x => if x=root then {a} else ∅

theorem valueEdges_reachable_iff (P : ScopedInstance (Fin n) D) (root y : Fin n) (a b : D) :
    ValueComponentPropagation.Reachable P.valueEdges (componentSeed root a) y b ↔
      P.ValueConnected (root,a) (y,b) := by
  constructor
  · intro h
    induction h with
    | initial x c hc =>
      by_cases hx : x=root
      · subst x
        have hca : c=a := by simpa only [componentSeed,if_true,Finset.mem_singleton] using hc
        subst c
        exact .refl
      · simp only [componentSeed,hx,if_false,Finset.not_mem_empty] at hc
    | step e he c d _ hcd ih =>
      obtain ⟨constraint,hconstraint,x,y,rfl⟩ := (P.mem_valueEdges e).mp he
      exact ih.tail ⟨constraint,hconstraint,x,y,rfl,rfl,hcd⟩
  · intro h
    have build {u v : Fin n×D} (h : P.ValueConnected u v) :
        ValueComponentPropagation.Reachable P.valueEdges (componentSeed u.1 u.2) v.1 v.2 := by
      induction h with
      | refl => exact .initial _ _ (by simp only [componentSeed,if_true,Finset.mem_singleton])
      | @tail u v huv hvw ih =>
        obtain ⟨c,hc,x,y,hx,hy,hxy⟩ := hvw
        let e : ValueComponentPropagation.Edge (Fin n) D := ((x.val,y.val),c.binaryProjection P.domains x y)
        have he : e∈P.valueEdges := (P.mem_valueEdges e).mpr ⟨c,hc,x,y,rfl⟩
        have hs : ValueComponentPropagation.Reachable P.valueEdges (componentSeed _ _) x.val u.2 := hx.symm ▸ ih
        have ht := ValueComponentPropagation.Reachable.step e he u.2 v.2 hs hxy
        exact hy ▸ ht
    exact build h

theorem mem_computedValueComponent (P : ScopedInstance (Fin n) D) (root y : Fin n) (a b : D) :
    b∈ValueComponentPropagation.run P.valueEdges (n*Fintype.card D+1) (componentSeed root a) y ↔
      P.ValueConnected (root,a) (y,b) := by
  rw [ValueComponentPropagation.run_eq_reachableSets P.valueEdges (componentSeed root a)
    (n*Fintype.card D+1) (by simp only [Fintype.card_fin]; omega)]
  exact (ValueComponentPropagation.mem_reachableSets _ _ y b).trans (P.valueEdges_reachable_iff root y a b)

end ImpDichotomy.CSP.ScopedInstance
