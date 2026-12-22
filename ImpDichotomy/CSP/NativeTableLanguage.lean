import ImpDichotomy.CSP.NativeDomainRestrictions
import ImpDichotomy.Semantics

/-!
# Named finite tables for actual native constraints

Each native constraint becomes its own relation symbol. Its original
argument positions are reindexed, and its actual subtype-valued rows are
stored by their underlying values. Solutions are equivalent after the
specified domains are retained, including at unused variable names.
Classical numbering is used only for this mathematical cover adapter;
no executable numbering or running-time claim is made here.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X D : Type} [Fintype D] {E : X → Finset D} {m k : ℕ}

namespace Constraint

noncomputable def argumentNumbers (c : Constraint X (fun x => (E x : Set D))) :
    c.Index ≃ Fin (Fintype.card c.Index) := Fintype.equivFin _

noncomputable def valueTable (c : Constraint X (fun x => (E x : Set D))) :
    Finset (Fin (Fintype.card c.Index) → D) := by
  classical
  exact (Set.toFinite c.relation).toFinset.image
    (fun a i => (a (c.argumentNumbers.symm i)).val)

theorem mem_valueTable (c : Constraint X (fun x => (E x : Set D)))
    (t : Fin (Fintype.card c.Index) → D) :
    t ∈ c.valueTable ↔ ∃ a ∈ c.relation,
      (fun i => (a (c.argumentNumbers.symm i)).val) = t := by
  classical
  simp only [valueTable, Finset.mem_image, Set.Finite.mem_toFinset]

theorem valueTable_satisfies_iff (c : Constraint X (fun x => (E x : Set D)))
    (a : ∀ x, (E x : Set D)) :
    (fun i => (a (c.scope (c.argumentNumbers.symm i))).val) ∈ c.valueTable ↔ c.Satisfies a := by
  rw [mem_valueTable]
  constructor
  · rintro ⟨b, hb, heq⟩
    have hba : b = fun i => a (c.scope i) := by
      funext i
      obtain ⟨q, rfl⟩ := c.argumentNumbers.symm.surjective i
      apply Subtype.ext
      exact congrFun heq q
    change (fun i => a (c.scope i)) ∈ c.relation
    rw [← hba]
    exact hb
  · intro ha
    exact ⟨fun i => a (c.scope i), ha, rfl⟩

theorem valueTable_closed (c : Constraint X (fun x => (E x : Set D)))
    {v : (Fin k → D) → D} (hE : ∀ x, IsSubuniverse v (E x : Set D))
    (hc : c.Compatible (fun x => restrictedOperation (hE x)))
    (t : Fin k → Fin (Fintype.card c.Index) → D) (ht : ∀ j, t j ∈ c.valueTable) :
    (fun i => v (fun j => t j i)) ∈ c.valueTable := by
  choose a ha heq using fun j => (c.mem_valueTable (t j)).mp (ht j)
  apply (c.mem_valueTable _).mpr
  refine ⟨Relations.productOperation (fun i => restrictedOperation (hE (c.scope i))) a,
    hc a ha, ?_⟩
  funext i
  change v (fun j => (a j (c.argumentNumbers.symm i)).val) = v (fun j => t j i)
  exact congrArg v (funext (fun j => congrFun (heq j) i))

end Constraint

namespace System

noncomputable def namedLanguage (P : System X (fun x => (E x : Set D)) m) : Language D where
  relationCount := m
  arity j := Fintype.card (P.constraint j).Index
  table j := (P.constraint j).valueTable

noncomputable def namedConstraint (P : System X (fun x => (E x : Set D)) m)
    (j : Fin m) : ImpDichotomy.Constraint P.namedLanguage X where
  symbol := j
  scope i := (P.constraint j).scope ((P.constraint j).argumentNumbers.symm i)

noncomputable def namedInstance (P : System X (fun x => (E x : Set D)) m) :
    Instance P.namedLanguage X := ⟨List.ofFn P.namedConstraint⟩

theorem namedConstraint_satisfied_iff (P : System X (fun x => (E x : Set D)) m)
    (j : Fin m) (a : ∀ x, (E x : Set D)) :
    (P.namedConstraint j).Satisfied (fun x => (a x).val) ↔ (P.constraint j).Satisfies a :=
  (P.constraint j).valueTable_satisfies_iff a

theorem namedInstance_solution_iff (P : System X (fun x => (E x : Set D)) m)
    (a : ∀ x, (E x : Set D)) :
    (fun x => (a x).val) ∈ P.namedInstance.Solutions ↔ a ∈ P.Solutions := by
  constructor
  · intro ha j
    exact (P.namedConstraint_satisfied_iff j a).mp
      (ha (P.namedConstraint j) (List.mem_ofFn.mpr ⟨j, rfl⟩))
  · intro ha c hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact (P.namedConstraint_satisfied_iff j a).mpr (ha j)

theorem namedInstance_respecting_nonempty_iff (P : System X (fun x => (E x : Set D)) m)
    (G : X → Finset D) (hGE : ∀ x, G x ⊆ E x) :
    (∃ a ∈ P.namedInstance.Solutions, Respects G a) ↔
      (P.restrictedSolutions (fun x => {a | a.val ∈ G x})).Nonempty := by
  constructor
  · rintro ⟨a, ha, hG⟩
    let b : ∀ x, (E x : Set D) := fun x => ⟨a x, hGE x (hG x)⟩
    exact ⟨b, (P.namedInstance_solution_iff b).mp ha, hG⟩
  · rintro ⟨a, ha, hG⟩
    exact ⟨fun x => (a x).val, (P.namedInstance_solution_iff a).mpr ha, hG⟩

theorem namedLanguage_preserves (P : System X (fun x => (E x : Set D)) m)
    {v : (Fin k → D) → D} (hE : ∀ x, IsSubuniverse v (E x : Set D))
    (hP : P.PreservedBy (fun x => restrictedOperation (hE x))) :
    Preserves P.namedLanguage v := by
  intro j a ha
  exact (P.constraint j).valueTable_closed hE (hP j) a ha

end System
end ImpDichotomy.CSP.Heterogeneous
