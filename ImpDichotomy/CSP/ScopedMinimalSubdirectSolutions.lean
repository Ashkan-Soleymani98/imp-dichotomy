import ImpDichotomy.CSP.CopiedMinimalSubdirect
import ImpDichotomy.CSP.NativeSubdirectSolutions

/-! # Actual subdirect solutions after a satisfiable minimal restriction

The old global solution relation must be subdirect. Source 8.5 then gives
all values of every actual new domain, once the restricted system has a
solution. This works for all four reduction types on arbitrary scoped names.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous Relations

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem IsMinimalReductionOfType.subdirectSolutions
    {kind : ReductionKind} {A B : ClosedDomains (X := X) w}
    (hmin : IsMinimalReductionOfType P kind A B)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hsub : (P.withDomains A.domains).HasSubdirectSolutions)
    (hsat : (P.withDomains B.domains).Solutions.Nonempty) :
    (P.withDomains B.domains).HasSubdirectSolutions := by
  classical
  have hQ : (P.domainSystem A).PreservedBy (P.domainOperations A) := P.domainSystem_compatible A htables
  have hQsub := (P.domainSystem_subdirect_solutions_iff A).mpr hsub
  have hQne : ((P.domainSystem A).restrictedSolutions (fun x => A.relative B x.val)).Nonempty := by
    obtain ⟨φ,hφ⟩ := hsat
    let a : ∀ x : P.vars,(A.domains x.val : Set D) :=
      fun x => ⟨φ x,hmin.1.1 x.val (hφ.1 x)⟩
    exact ⟨a,(P.domainSystem_restrictedSolutions_iff A B a).mpr hφ⟩
  have hfull := Heterogeneous.IsMinimalReductionOfType.copied_native_subdirect hmin (fun x : P.vars => x.val)
    (fun x => x.property) hQ hw hr hQsub hQne
  intro x b hb
  let a : (A.domains x.val : Set D) := ⟨b,hmin.1.1 x.val hb⟩
  obtain ⟨u,hu,hux⟩ := hfull x ⟨a,hb⟩
  have hsol : (fun y => (u y).val.val)∈(P.withDomains B.domains).Solutions :=
    (P.domainSystem_restrictedSolutions_iff A B (fun y => (u y).val)).mp
      ⟨hu,fun y => (u y).property⟩
  exact ⟨_,hsol,congrArg (fun z => z.val.val) hux⟩

end ImpDichotomy.CSP.ScopedInstance
