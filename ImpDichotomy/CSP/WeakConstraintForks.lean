import ImpDichotomy.CSP.CrucialIdentityCovers
import ImpDichotomy.CSP.MinimalMemberRemoval

/-!
# Actual coordinate congruences under constraint weakening

Predicate implication carries every actual one-variable solution/update
witness to the weaker constraint.  Scope inclusion supplies a concrete
old occurrence at the selected physical variable.  Thus every new
coordinate congruence lies above an actual old coordinate congruence,
and the first-characteristic comparison follows from finite minimality.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m l k : ℕ} [DecidableEq X]

theorem Constraint.semanticFork_mono {c d : Constraint X A}
    (hpred : c.predicate ⊆ d.predicate) (x : X) : c.semanticFork x ⊆ d.semanticFork x := by
  rintro ⟨a, b⟩ ⟨s, hsx, hs, hup⟩
  exact ⟨s, hsx, hpred hs, hpred hup⟩

namespace ForkData

variable [∀ x, Nonempty (A x)]
    {P : System X A m} {Q : System X A l}
    [∀ j, DecidableEq (P.constraint j).Index] [∀ j, DecidableEq (Q.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) (G : ForkData Q w)

theorem congruenceAt_le_of_weakening {x : X} (p : OccurrenceAt P x) (q : OccurrenceAt Q x)
    (hinjP : Function.Injective (P.constraint p.val.constraint).scope)
    (hinjQ : Function.Injective (Q.constraint q.val.constraint).scope)
    (hweak : (Q.constraint q.val.constraint).WeakerOrEquivalent (P.constraint p.val.constraint)) :
    F.congruenceAt p ≤ G.congruenceAt q := by
  intro a b hab
  apply (G.congruenceAt_iff_semanticFork q hinjQ a b).mpr
  exact Constraint.semanticFork_mono hweak.2 x ((F.congruenceAt_iff_semanticFork p hinjP a b).mp hab)

theorem exists_old_congruence_below {x : X} (q : OccurrenceAt Q x)
    (hinjP : ∀ j, Function.Injective (P.constraint j).scope)
    (hinjQ : Function.Injective (Q.constraint q.val.constraint).scope)
    (hweak : ∃ i : Fin m, (Q.constraint q.val.constraint).WeakerOrEquivalent (P.constraint i)) :
    ∃ p : OccurrenceAt P x, F.congruenceAt p ≤ G.congruenceAt q := by
  obtain ⟨j, hj⟩ := hweak
  have hxQ : x ∈ (Q.constraint q.val.constraint).scopeVariables := ⟨q.val.argument, q.property⟩
  obtain ⟨i, hi⟩ := hj.1 hxQ
  let p : OccurrenceAt P x := ⟨⟨j, i⟩, hi⟩
  exact ⟨p, F.congruenceAt_le_of_weakening G p q (hinjP j) hinjQ hj⟩

theorem firstCharacteristic_le_of_identity_cover [∀ x, Finite (A x)]
    (hinjP : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ x, Set (A x)) (hcr : Q.IsCrucial w D) (hcover : ExpandedCovering P id Q) (x : X) :
    FamilyLe (G.firstCharacteristic x) (F.firstCharacteristic x) := by
  apply minimalMembers_familyLe
  rintro c ⟨q, rfl⟩
  obtain ⟨hqinj, hweak⟩ := hcr.identity_cover_constraint_weakening hcover q.val.constraint
  obtain ⟨p, hp⟩ := F.exists_old_congruence_below G q hinjP hqinj hweak
  exact ⟨F.congruenceAt p, ⟨p, rfl⟩, hp⟩

end ForkData
end ImpDichotomy.CSP.Heterogeneous
