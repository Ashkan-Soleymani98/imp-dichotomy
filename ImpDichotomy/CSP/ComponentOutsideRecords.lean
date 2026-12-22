import ImpDichotomy.CSP.ComponentLinkTables

/-!
# Indexed actual outside congruence records for auxiliary variables

Each record supplies both the actual parent variable and actual outside
congruence.  Completeness and soundness come from the proved occurrence
enumeration; no auxiliary indexing certificate is supplied.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

abbrev OutsideRecord (root : Fin m) :=
  Σ x : F.componentMinVariables root, OperationCongruence (w x.val)

noncomputable def outsideRecords (root : Fin m) : List (F.OutsideRecord root) :=
  (F.componentMinVariables root).attach.toList.flatMap (fun x =>
    (F.outsideCongruenceList root x.val).map (fun c => ⟨x, c⟩))

theorem outsideRecords_sound (root : Fin m) {record : F.OutsideRecord root}
    (hrecord : record ∈ F.outsideRecords root) : record.2 ∈ F.outsideCongruences root record.1.val := by
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hrecord
  obtain ⟨c, hc, heq⟩ := List.mem_map.mp hx
  subst record
  exact (F.mem_outsideCongruenceList root x.val c).mp hc

theorem outsideRecords_complete (root : Fin m) (x : F.componentMinVariables root)
    (p : OccurrenceAt P x.val) (hp : p.val.constraint ∉ F.componentConstraints root) :
    (⟨x, F.congruenceAt p⟩ : F.OutsideRecord root) ∈ F.outsideRecords root := by
  apply List.mem_flatMap.mpr
  refine ⟨x, by simp, ?_⟩
  exact List.mem_map.mpr ⟨F.congruenceAt p,
    (F.mem_outsideCongruenceList root x.val _).mpr ⟨p, hp, rfl⟩, rfl⟩

theorem outsideRecords_irreducible (root : Fin m) (j : Fin (F.outsideRecords root).length) :
    IsIrreducibleCongruence ((F.outsideRecords root).get j).2 :=
  F.outsideCongruence_irreducible root (F.outsideRecords_sound root (List.get_mem _ _))

end ImpDichotomy.CSP.Heterogeneous.ForkData
