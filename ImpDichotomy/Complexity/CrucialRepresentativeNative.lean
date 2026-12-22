import ImpDichotomy.Complexity.CrucialRepresentativeInstances
import ImpDichotomy.CSP.NativeMaximalCrucialFamilies

/-! # Native cruciality applies to the literal first-representative writer output -/

namespace ImpDichotomy.Complexity.CrucialRepresentativeMachine

open Algorithm Algebra CSP.ScopedInstance CrucialMaskMachine CSP.Relations
open CSP.Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {n N : ℕ}

instance nativePool_indexDecidableEq (vars : Finset (Fin n)) (domains : CSP.Domains (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ vars) (i : Fin N) :
    DecidableEq (nativePool vars domains typed hscopes i).Index :=
  inferInstanceAs (DecidableEq (typed i).scope)

theorem poolLe_eq_nativePoolLe (vars : Finset (Fin n)) (domains : CSP.Domains (Fin n) D)
    (hne : ∀ x : vars,(domains x.val).Nonempty)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ vars)
    (pool : Fin N → Clause (D := D)) (hreps : ∀ i,ScopedTableMachine.Represents (typed i) (pool i)) :
    CrucialMaskMachine.poolLe (List.ofFn domains) pool =
      NativeWeakeningPools.poolLe (nativePool vars domains typed hscopes) :=
  poolLe_eq_native vars domains hne typed hscopes pool hreps

noncomputable def nativeRepresentativeEquiv (P : CSP.ScopedInstance (Fin n) D)
    (hne : P.NonemptyDomains)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ P.vars)
    (pool : Fin N → Clause (D := D)) (hreps : ∀ i,ScopedTableMachine.Represents (typed i) (pool i))
    (flags : Fin N → Bool) :
    Fin (representativeInstance P typed hscopes pool flags).constraints.length ≃
      NativeWeakeningPools.FirstIndices (nativePool P.vars P.domains typed hscopes) (active flags) :=
  (representativeEquiv P typed hscopes pool flags).trans
    (Equiv.subtypeEquivRight (fun i => by
      rw [poolLe_eq_nativePoolLe P.vars P.domains (fun x => hne x.val x.property) typed hscopes pool hreps]))

theorem nativeRepresentative_domainConstraint (P : CSP.ScopedInstance (Fin n) D)
    (hne : P.NonemptyDomains)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ P.vars)
    (pool : Fin N → Clause (D := D)) (hreps : ∀ i,ScopedTableMachine.Represents (typed i) (pool i))
    (flags : Fin N → Bool) {r : ℕ} {w : (Fin r → D) → D}
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (j : Fin (representativeInstance P typed hscopes pool flags).constraints.length) :
    ((representativeInstance P typed hscopes pool flags).domainSystem ⟨P.domains,hclosed⟩).constraint j =
      nativePool P.vars P.domains typed hscopes (nativeRepresentativeEquiv P hne typed hscopes pool hreps flags j).val :=
  representative_domainConstraint P typed hscopes pool flags ⟨P.domains,hclosed⟩ j

theorem literal_representative_isCrucial (P : CSP.ScopedInstance (Fin n) D)
    (hne : P.NonemptyDomains)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ P.vars)
    (pool : Fin N → Clause (D := D)) (hreps : ∀ i,ScopedTableMachine.Represents (typed i) (pool i))
    (flags : Fin N → Bool) {r M : ℕ} {w : (Fin r → D) → D}
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (source : CSP.Heterogeneous.System P.vars (fun x => (P.domains x.val : Set D)) M)
    (hsource : ∀ i : Fin N,∃ j,(nativePool P.vars P.domains typed hscopes i).WeakerOrEquivalent (source.constraint j))
    (hcomplete : NativeWeakeningPools.Complete (nativePool P.vars P.domains typed hscopes) source
      (fun x => (⟨P.domains,hclosed⟩ : ClosedDomains w).operation x.val) Finset.univ)
    (hup : CoverageDeletion.Upward Finset.univ (active flags) (CrucialMaskMachine.poolLe (List.ofFn P.domains) pool))
    {Z : Type} (target : Set Z) (fibre : Z → Set (∀ x : P.vars,(P.domains x.val : Set D)))
    (hfull : ∀ i,CoverageDeletion.Minimal (active flags) (CrucialMaskMachine.poolLe (List.ofFn P.domains) pool) i →
      CoverageDeletion.Full target fibre (fun j => (nativePool P.vars P.domains typed hscopes j).predicate)
        (CoverageDeletion.remove (active flags) (CrucialMaskMachine.poolLe (List.ofFn P.domains) pool) i))
    (hnodummy : ∀ i,CSP.Relations.NoDummy (nativePool P.vars P.domains typed hscopes i).relation)
    (z : Z) (hz : z ∈ target) (hfibre : (fibre z).Nonempty)
    (B : ∀ x : P.vars,Set (P.domains x.val : Set D))
    (hB : ∀ a,a ∈ fibre z ↔ ∀ x,a x ∈ B x)
    (homit : ¬∃ a ∈ fibre z,CoverageDeletion.Holds (active flags)
      (fun j => (nativePool P.vars P.domains typed hscopes j).predicate) a) :
    ((representativeInstance P typed hscopes pool flags).domainSystem ⟨P.domains,hclosed⟩).IsCrucial
      (fun x => (⟨P.domains,hclosed⟩ : ClosedDomains w).operation x.val) B := by
  let hp := poolLe_eq_nativePoolLe P.vars P.domains (fun x => hne x.val x.property) typed hscopes pool hreps
  apply NativeWeakeningPools.literalSystem_isCrucial
    (nativePool P.vars P.domains typed hscopes) Finset.univ (active flags) source _
    (fun i _ => hsource i) hcomplete (by rwa [←hp]) target fibre (by simpa only [←hp] using hfull)
    (nativeRepresentativeEquiv P hne typed hscopes pool hreps flags)
    _ (nativeRepresentative_domainConstraint P hne typed hscopes pool hreps flags hclosed)
    (fun i _ => hnodummy i) z hz hfibre B hB homit

end ImpDichotomy.Complexity.CrucialRepresentativeMachine
