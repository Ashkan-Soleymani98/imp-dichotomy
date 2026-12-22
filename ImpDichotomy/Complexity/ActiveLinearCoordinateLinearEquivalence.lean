import ImpDichotomy.Complexity.ActiveLinearCoordinateEquivalence

/-! # Reindexing active field arrays preserves independence and affine spans -/

namespace ImpDichotomy.Complexity.ActiveLinearCoordinateMachine

open Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

noncomputable def linearEquivalence (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (p : ℕ) [Fact p.Prime] (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) :
    (PrimeSlot w hm P hclosed hne p → ZMod p) ≃ₗ[ZMod p] (Fin (columns w hm p raw).length → ZMod p) :=
  LinearEquiv.piCongrLeft' (ZMod p) (fun _ : PrimeSlot w hm P hclosed hne p => ZMod p)
    (coordinateEquivalence w hm P hclosed hne p raw hraw)

theorem transport_independent {I : Type} (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (p : ℕ) [Fact p.Prime] (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)
    (directions : I → Fin (columns w hm p raw).length → ZMod p)
    (hli : LinearIndependent (ZMod p) directions) :
    LinearIndependent (ZMod p) (fun i => (linearEquivalence w hm P hclosed hne p raw hraw).symm (directions i)) :=
  hli.map' (linearEquivalence w hm P hclosed hne p raw hraw).symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr (linearEquivalence w hm P hclosed hne p raw hraw).symm.injective)

theorem transport_span {I : Type} (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (p : ℕ) [Fact p.Prime] (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)
    (directions : I → Fin (columns w hm p raw).length → ZMod p) :
    Submodule.span (ZMod p) (Set.range (fun i => (linearEquivalence w hm P hclosed hne p raw hraw).symm (directions i)))=
      (Submodule.span (ZMod p) (Set.range directions)).map
        (linearEquivalence w hm P hclosed hne p raw hraw).symm.toLinearMap := by
  rw [Submodule.map_span]
  apply congrArg (Submodule.span (ZMod p))
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨directions i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨a,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

end ImpDichotomy.Complexity.ActiveLinearCoordinateMachine
