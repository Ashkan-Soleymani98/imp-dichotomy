import ImpDichotomy.Complexity.ScopedArcNormalizationCorrectness
import ImpDichotomy.CSP.ArcConsistencyLocalClosure

/-! # Actual scoped arc normalization retains the original compatible operation -/

namespace ImpDichotomy.Complexity.ScopedArcNormalizationMachine

open Algorithm Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {R n m : ℕ}

theorem normalizedDomains_isSubuniverse (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (w : (Fin m → D) → D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) :
    ∀x,IsSubuniverse w (normalizedDomains P hcard x : Set D) := by
  have ht : ∀c∈(ScopedPaletteMachine.numberedInstance P hcard).constraints,
      ∀a : Fin m → Fin ((RelationPaletteMachine.language D R).arity c.symbol) → D,
        (∀i,a i∈(RelationPaletteMachine.language D R).table c.symbol) →
          (fun x => w (fun i => a i x))∈(RelationPaletteMachine.language D R).table c.symbol := by
    intro c hc
    obtain ⟨source,_,rfl⟩:=List.mem_map.mp hc
    exact ScopedPaletteMachine.numberedConstraint_preserves w P source.val source.property (hcard _ source.property)
      (htables _ source.property)
  have hs := CSP.stabilized_isSubuniverse_of_listed (ScopedPaletteMachine.numberedInstance P hcard) w
    (ScopedPaletteMachine.numberedDomains P) (fun i => hclosed ((finiteScopeIndex P.vars).symm i).val) ht
  intro x
  by_cases hx : x∈P.vars
  · simpa only [normalizedDomains,ScopedDomainRestoreMachine.restoredDomains,dif_pos hx] using
      hs (finiteScopeIndex P.vars ⟨x,hx⟩)
  · rw [normalizedDomains_inactive P hcard x hx]
    exact hclosed x

end ImpDichotomy.Complexity.ScopedArcNormalizationMachine
