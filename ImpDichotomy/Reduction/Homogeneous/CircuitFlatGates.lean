import ImpDichotomy.Reduction.Homogeneous.CircuitSemantics

/-! # The finite gate-equation list of an actual backwards-referencing circuit -/

namespace ImpDichotomy.Reduction.Homogeneous

def CircuitGate.mapRef {A B : Type} (f : A → B) : CircuitGate A → CircuitGate B
  | .add a b => .add (f a) (f b)
  | .scale c a => .scale c (f a)

theorem CircuitGate.eval_mapRef {A B V : Type} [Add V] [SMul ℚ V]
    (f : A → B) (g : CircuitGate A) (v : B → V) :
    (g.mapRef f).eval v=g.eval (v ∘ f) := by cases g <;> rfl

namespace Circuit

def flatGates {I : Type} {n : ℕ} : Circuit I n → Fin n → CircuitGate (I ⊕ Fin n)
  | .empty => Fin.elim0
  | @append _ k C g => Fin.snoc
      (fun i => (C.flatGates i).mapRef (Sum.map id Fin.castSucc))
      (g.mapRef (Sum.map id Fin.castSucc))

theorem flatGates_satisfies_iff {I V : Type} [Add V] [SMul ℚ V] {n : ℕ}
    (C : Circuit I n) (input : I → V) (y : Fin n → V) :
    (∀ i,y i=(C.flatGates i).eval (Sum.elim input y)) ↔ C.Satisfies input y := by
  induction C with
  | empty => simp [Circuit.Satisfies]
  | @append n C g ih =>
    have he : (Sum.elim input y) ∘ Sum.map id Fin.castSucc=
        Sum.elim input (fun i => y i.castSucc) := by
      funext ref
      cases ref <;> rfl
    rw [Circuit.Satisfies,←ih]
    constructor
    · intro h
      refine ⟨fun i => ?_,?_⟩
      · simpa only [flatGates,Fin.snoc_castSucc,CircuitGate.eval_mapRef,he] using h i.castSucc
      · simpa only [flatGates,Fin.snoc_last,CircuitGate.eval_mapRef,he] using h (Fin.last n)
    · rintro ⟨hp,hl⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [flatGates,Fin.snoc_last,CircuitGate.eval_mapRef,he] using hl
      · simpa only [flatGates,Fin.snoc_castSucc,CircuitGate.eval_mapRef,he] using hp j

end Circuit
end ImpDichotomy.Reduction.Homogeneous
