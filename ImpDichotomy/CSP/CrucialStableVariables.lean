import ImpDichotomy.CSP.ComponentSelectionConsequences

/-!
# Actual stable variables and the next component in source 9.6

Stability means pairwise adjacency of all coordinate congruences that
actually occur at a variable. Cruciality's incidence connectedness shows
that a disconnected bridge graph has an occurring nonstable variable.
An oldest such variable is chosen from the actual finite variable set.
Its minimal occurrence produces a literal MinVar-containing component.
No next-cover or characteristic-progress theorem is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m r : ℕ}
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin r → A x) → A x}

namespace ForkData

variable (F : ForkData P w)

def IsStable (x : X) : Prop :=
  ∀ c∈F.coordinateCongruences x,∀ d∈F.coordinateCongruences x,AreAdjacent c d

def MinimalCongruencesAdjacent : Prop :=
  ∀ x,∀ c∈F.firstCharacteristic x,∀ d∈F.firstCharacteristic x,AreAdjacent c d

theorem isStable_of_not_occurs {x : X} (hx : ¬P.Occurs x) : F.IsStable x := by
  rintro c ⟨p,_⟩
  exact (hx ⟨p⟩).elim

theorem occurs_of_not_stable {x : X} (hx : ¬F.IsStable x) : P.Occurs x := by
  by_contra hnot
  exact hx (F.isStable_of_not_occurs hnot)

theorem connected_of_crucial_all_stable {D : ∀ x,Set (A x)}
    (hcr : P.IsCrucial w D) (hstable : ∀ x,F.IsStable x) : F.IsConnected := by
  intro j s
  apply Relation.ReflTransGen.mono (r := P.SharesVariable) (fun a b hab => ?_)
    (hcr.incidence_connected j s)
  obtain ⟨i,i',hi⟩ := hab
  let p := OccurrenceAt.argument P a i
  let q : OccurrenceAt P ((P.constraint a).scope i) := ⟨⟨b,i'⟩,hi.symm⟩
  obtain ⟨B,hB,href⟩ := hstable _ (F.congruenceAt p) ⟨p,rfl⟩ (F.congruenceAt q) ⟨q,rfl⟩
  exact ⟨i,i',F.adjacent_of_common_bridge p q hB href⟩

theorem exists_nonstable_of_crucial_not_connected {D : ∀ x,Set (A x)}
    (hcr : P.IsCrucial w D) (hnot : ¬F.IsConnected) : ∃ x,¬F.IsStable x := by
  by_contra hnone
  apply hnot
  apply F.connected_of_crucial_all_stable hcr
  intro x
  by_contra hx
  exact hnone ⟨x,hx⟩

theorem exists_oldest_nonstable [Finite X] {D : ∀ x,Set (A x)}
    (hcr : P.IsCrucial w D) (hnot : ¬F.IsConnected) (birth : X → ℕ) :
    ∃ x,¬F.IsStable x ∧ P.Occurs x ∧ ∀ y,¬F.IsStable y → birth x≤birth y := by
  classical
  obtain ⟨x,hx,hmin⟩ := Set.exists_min_image {x | ¬F.IsStable x} birth (Set.toFinite _)
    (F.exists_nonstable_of_crucial_not_connected hcr hnot)
  exact ⟨x,hx,F.occurs_of_not_stable hx,fun y hy => hmin y hy⟩

theorem exists_minimal_nonadjacent_of_not_minimalCongruencesAdjacent
    (hnot : ¬F.MinimalCongruencesAdjacent) :
    ∃ x,∃ p q : OccurrenceAt P x,
      F.congruenceAt p∈F.firstCharacteristic x ∧ F.congruenceAt q∈F.firstCharacteristic x ∧
      ¬AreAdjacent (F.congruenceAt p) (F.congruenceAt q) ∧ F.congruenceAt p≠F.congruenceAt q := by
  classical
  unfold MinimalCongruencesAdjacent at hnot
  push_neg at hnot
  obtain ⟨x,c,hc,d,hd,hbad⟩ := hnot
  obtain ⟨p,hp⟩ := hc.1
  obtain ⟨q,hq⟩ := hd.1
  have hbad' : ¬AreAdjacent (F.congruenceAt p) (F.congruenceAt q) := by rwa [hp,hq]
  refine ⟨x,p,q,hp.symm ▸ hc,hq.symm ▸ hd,hbad',?_⟩
  intro heq
  exact hbad' (heq ▸ adjacent_self (F.irreducibleAt p).proper)

theorem nonempty_index_of_crucial_not_connected {D : ∀ x,Set (A x)}
    (hcr : P.IsCrucial w D) (hnot : ¬F.IsConnected) (j : Fin m) :
    Nonempty (P.constraint j).Index := by
  by_contra hnone
  have hisolated : ∀ s,¬P.SharesVariable j s := by
    rintro _ ⟨i,_,_⟩
    exact hnone ⟨i⟩
  have heq : ∀ s,s=j := fun s => (Relation.reflTransGen_iff_eq hisolated).mp (hcr.incidence_connected j s)
  apply hnot
  intro a b
  have hab := (heq a).trans (heq b).symm
  subst b
  exact .refl

theorem minimal_occurrence_component_contains_variable [Fintype X] [∀ x,Finite (A x)]
    {x : X} (p : OccurrenceAt P x) (hp : F.congruenceAt p∈F.firstCharacteristic x) :
    x∈F.componentMinVariables p.val.constraint :=
  (F.mem_componentMinVariables p.val.constraint x).mpr
    ⟨p,F.componentConstraints_root p.val.constraint,hp⟩

end ForkData
end ImpDichotomy.CSP.Heterogeneous
