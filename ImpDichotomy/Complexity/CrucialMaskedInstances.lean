import ImpDichotomy.Complexity.CrucialMaskPreorder
import ImpDichotomy.CSP.ScopedConstraintCarriers
import Mathlib.Data.List.NodupEquivFin

/-!
# Exact typed instances emitted by enabled-clause masks

Selection uses the original pool positions in their literal order. Duplicate
clauses remain distinct pool entries. The reader retains the original
variable word and domain table, including unused names and nullaries.
-/

namespace ImpDichotomy.Complexity.CrucialMaskMachine

open Algorithm CSP.ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n N : ℕ}

def selectedIndices (flags : Fin N → Bool) : List (Fin N) := (List.finRange N).filter flags

theorem mem_selectedIndices (flags : Fin N → Bool) (i : Fin N) :
    i ∈ selectedIndices flags ↔ flags i=true := by
  simp only [selectedIndices,List.mem_filter,List.mem_finRange,true_and]

theorem selectedIndices_nodup (flags : Fin N → Bool) : (selectedIndices flags).Nodup :=
  (List.nodup_finRange N).filter _

private theorem flatMap_flags {I C : Type} (flags : I → Bool) (pool : I → C) (indices : List I) :
    indices.flatMap (fun i => if flags i then [pool i] else []) = (indices.filter flags).map pool := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
      cases h : flags i <;> simp [h,ih]

theorem rows_pack_eq (flags : Fin N → Bool) (pool : Fin N → Clause (D := D)) :
    rows (pack flags pool)=(selectedIndices flags).map pool := by
  simp only [rows,pack,List.ofFn_eq_map,List.flatMap_map,Function.comp_def,piece]
  exact flatMap_flags flags pool _

def selectedInstance (P : CSP.ScopedInstance (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ P.vars) (flags : Fin N → Bool) :
    CSP.ScopedInstance (Fin n) D where
  vars := P.vars
  domains := P.domains
  constraints := (selectedIndices flags).map typed
  scopes_subset := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact hscopes i

theorem selectedInstance_represents (P : CSP.ScopedInstance (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ P.vars)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (pool : Fin N → Clause (D := D)) (hreps : ∀ i,ScopedTableMachine.Represents (typed i) (pool i))
    (flags : Fin N → Bool) :
    ScopedInstanceMachine.Represents (selectedInstance P typed hscopes flags)
      (query (raw,pack flags pool)) := by
  refine ⟨hraw.1,hraw.2.1,?_⟩
  change List.Forall₂ ScopedTableMachine.Represents ((selectedIndices flags).map typed) (rows (pack flags pool))
  rw [rows_pack_eq]
  induction selectedIndices flags with
  | nil => exact .nil
  | cons i indices ih => exact .cons (hreps i) ih

theorem selectedInstance_solutions (P : CSP.ScopedInstance (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ P.vars) (flags : Fin N → Bool) (a : P.vars → D) :
    a ∈ (selectedInstance P typed hscopes flags).Solutions ↔
      (∀ x,a x∈P.domains x.val) ∧
        ∀ i,flags i=true → (fun x : (typed i).scope => a ⟨x.val,hscopes i x.property⟩)∈(typed i).table := by
  constructor
  · rintro ⟨ha,hclauses⟩
    refine ⟨ha,?_⟩
    intro i hi
    exact hclauses (typed i) (List.mem_map.mpr ⟨i,(mem_selectedIndices flags i).mpr hi,rfl⟩)
  · rintro ⟨ha,hclauses⟩
    refine ⟨ha,?_⟩
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact hclauses i ((mem_selectedIndices flags i).mp hi)

def selectedPoolIndex {C : Type} (typed : Fin N → C) (flags : Fin N → Bool)
    (j : Fin ((selectedIndices flags).map typed).length) : Fin N :=
  (selectedIndices flags).get ⟨j.val,by simpa only [List.length_map] using j.isLt⟩

theorem selectedInstance_domainConstraint (P : CSP.ScopedInstance (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ P.vars) (flags : Fin N → Bool) {r : ℕ}
    {w : (Fin r → D) → D} (A : ClosedDomains (X := Fin n) w)
    (j : Fin (selectedInstance P typed hscopes flags).constraints.length) :
    (selectedInstance P typed hscopes flags).domainConstraint A j =
      (typed (selectedPoolIndex typed flags j)).onCarriers P.vars
        (hscopes (selectedPoolIndex typed flags j)) A.domains := by
  have heq : (selectedInstance P typed hscopes flags).constraints.get j =
      typed (selectedPoolIndex typed flags j) := by
    simp only [selectedInstance,selectedPoolIndex,List.get_eq_getElem,List.getElem_map]
  exact CSP.ScopedConstraint.onCarriers_congr P.vars A.domains _ _ heq
    ((selectedInstance P typed hscopes flags).scopes_subset _ (List.get_mem _ j))
    (hscopes (selectedPoolIndex typed flags j))

end ImpDichotomy.Complexity.CrucialMaskMachine
