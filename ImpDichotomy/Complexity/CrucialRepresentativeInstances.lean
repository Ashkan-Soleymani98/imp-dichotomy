import ImpDichotomy.Complexity.CrucialPoolNativeOrder
import ImpDichotomy.Complexity.MachineCrucialRepresentativeQuery

/-!
# Literal first-representative query as a typed finite constraint system

The writer keeps the first enabled minimal position in each mutual
scope-aware weakening class. Its constraint list and index equivalence
are proved exactly, rather than only up to equality of solution sets.
-/

namespace ImpDichotomy.Complexity.CrucialRepresentativeMachine

open Algorithm CSP.ScopedInstance CrucialMaskMachine CSP.Relations

variable {D : Type} [Fintype D] [DecidableEq D] {n N : ℕ}

def representativeInstance (P : CSP.ScopedInstance (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ P.vars)
    (pool : Fin N → Clause (D := D)) (flags : Fin N → Bool) : CSP.ScopedInstance (Fin n) D :=
  selectedInstance P typed hscopes (representativeFlags (List.ofFn P.domains) pool flags)

theorem query_represents (P : CSP.ScopedInstance (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ P.vars)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (pool : Fin N → Clause (D := D)) (hreps : ∀ i,ScopedTableMachine.Represents (typed i) (pool i))
    (flags : Fin N → Bool) (probes : List (CrucialFibreCoverageMachine.Probe (D := D))) (running : Bool) :
    ScopedInstanceMachine.Represents (representativeInstance P typed hscopes pool flags)
      (query ((probes,raw),(running,pack flags pool))) := by
  have heq : query ((probes,raw),(running,pack flags pool)) =
      CrucialMaskMachine.query (raw,pack (representativeFlags (List.ofFn P.domains) pool flags) pool) := by
    simp only [query,rows,hraw.2.1,mask_pack,CrucialMaskMachine.query]
  rw [heq]
  exact selectedInstance_represents P typed hscopes raw hraw pool hreps _

theorem representative_selected_mem (domains : List (Finset D)) (pool : Fin N → Clause (D := D))
    (flags : Fin N → Bool) (i : Fin N) :
    i ∈ selectedIndices (representativeFlags domains pool flags) ↔
      i ∈ CoverageDeletion.firsts (active flags) (poolLe domains pool) := by
  rw [mem_selectedIndices,CoverageDeletion.mem_firsts]
  exact entry_pack domains pool flags i

noncomputable def representativeEquiv (P : CSP.ScopedInstance (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ P.vars)
    (pool : Fin N → Clause (D := D)) (flags : Fin N → Bool) :
    Fin (representativeInstance P typed hscopes pool flags).constraints.length ≃
      {i // i ∈ CoverageDeletion.firsts (active flags) (poolLe (List.ofFn P.domains) pool)} :=
  (finCongr (List.length_map (as := selectedIndices
    (representativeFlags (List.ofFn P.domains) pool flags)) (f := typed))).trans
    (((selectedIndices_nodup _).getEquiv _).trans
      (Equiv.subtypeEquivRight (representative_selected_mem (List.ofFn P.domains) pool flags)))

theorem representativeEquiv_val (P : CSP.ScopedInstance (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ P.vars)
    (pool : Fin N → Clause (D := D)) (flags : Fin N → Bool)
    (j : Fin (representativeInstance P typed hscopes pool flags).constraints.length) :
    (representativeEquiv P typed hscopes pool flags j).val =
      selectedPoolIndex typed (representativeFlags (List.ofFn P.domains) pool flags) j := rfl

theorem representative_domainConstraint (P : CSP.ScopedInstance (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ P.vars)
    (pool : Fin N → Clause (D := D)) (flags : Fin N → Bool) {r : ℕ}
    {w : (Fin r → D) → D} (A : ClosedDomains (X := Fin n) w)
    (j : Fin (representativeInstance P typed hscopes pool flags).constraints.length) :
    (representativeInstance P typed hscopes pool flags).domainConstraint A j =
      nativePool P.vars A.domains typed hscopes (representativeEquiv P typed hscopes pool flags j).val := by
  exact selectedInstance_domainConstraint P typed hscopes _ A j

end ImpDichotomy.Complexity.CrucialRepresentativeMachine
