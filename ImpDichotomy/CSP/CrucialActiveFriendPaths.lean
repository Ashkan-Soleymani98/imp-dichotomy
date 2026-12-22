import ImpDichotomy.CSP.CrucialPopulationConnectivity
import ImpDichotomy.CSP.OccurrenceCharacteristicStrength

/-!
# Cruciality connects precisely the active score variables

The subtype graph uses scores greater than one. Its paths are derived
from actual crucial constraint incidence, and every intermediate vertex
is proved occurring. Unused declared variables do not enter this graph.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x}

theorem System.occurs_iff_mem_occurringVariables (x : X) : P.Occurs x ↔ x∈P.occurringVariables := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.val.constraint,p.val.argument,p.property⟩
  · rintro ⟨j,i,hi⟩
    exact ⟨⟨⟨j,i⟩,hi⟩⟩

theorem System.Friends.occurs_right {x y : X} (hfriend : P.Friends x y) (hx : P.Occurs x) :
    P.Occurs y := by
  rcases hfriend with rfl | ⟨j,_,i,hi⟩
  · exact hx
  · exact (P.occurs_iff_mem_occurringVariables y).mpr ⟨j,i,hi⟩

theorem ForkData.active_friends_connected [∀ x,Finite (A x)] (F : ForkData P w)
    (domains : ∀ x,Set (A x)) (hcr : P.IsCrucial w domains)
    (a b : {x : X // 1<strength optimalUpward (F.characteristic x)}) :
    Relation.ReflTransGen (fun u v : {x : X // 1<strength optimalUpward (F.characteristic x)} =>
      P.Friends u.val v.val) a b := by
  have ha := (F.occurs_iff_one_lt_characteristic_strength a.val).mpr a.property
  have hb := (F.occurs_iff_one_lt_characteristic_strength b.val).mpr b.property
  have hpath := hcr.occurring_friends_connected
    ((P.occurs_iff_mem_occurringVariables a.val).mp ha)
    ((P.occurs_iff_mem_occurringVariables b.val).mp hb)
  have hlift : ∀ z,Relation.ReflTransGen P.Friends a.val z →
      ∃ hy : 1<strength optimalUpward (F.characteristic z),
      Relation.ReflTransGen (fun u v : {x : X // 1<strength optimalUpward (F.characteristic x)} =>
        P.Friends u.val v.val) a ⟨z,hy⟩ := by
    intro z hz
    induction hz with
    | refl => exact ⟨a.property,.refl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨hy,ih⟩ := ih
      have hz := (F.occurs_iff_one_lt_characteristic_strength z).mp
        (hyz.occurs_right ((F.occurs_iff_one_lt_characteristic_strength y).mpr hy))
      exact ⟨hz,ih.tail hyz⟩
  exact (hlift b.val hpath).choose_spec

end ImpDichotomy.CSP.Heterogeneous
