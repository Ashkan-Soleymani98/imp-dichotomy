import ImpDichotomy.CSP.MinimalLinearFibrePrimeExtensions
import ImpDichotomy.CSP.NativeDomainExtensions
import ImpDichotomy.CSP.CrucialInstances

/-! # Source 9.15 for an actual one-constraint crucial system

The literal all-weaker witness supplies the needed proper-extension
solutions. Every actual relation tuple inside the smaller domains extends
over unused variables, so crucial UNSAT excludes precisely that fibre.
No one-consistency of the unsatisfiable restriction is required.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations AlgebraicReductions

variable {X : Type} {A : X→Type} [∀ x,Finite (A x)] {k : ℕ}
    {P : System X A 1} [∀ j,DecidableEq (P.constraint j).Index]
    {w : ∀ x,(Fin k→A x)→A x}

theorem System.IsCrucial.exists_prime_extension_of_single_constraint
    (D : ∀ x,Set (A x)) (hcr : P.IsCrucial w D)
    (hD : ∀ x,IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (w x)) (D x))
    (hP : P.PreservedBy w) (hinj : Function.Injective (P.constraint 0).scope)
    (hw : ∀ x,IsIdempotent (w x)) (hk : 3≤k) :
    ∃ p : ℕ,p.Prime ∧ IsIdempotent (sumOperation (G := ZMod p) (k := k)) ∧
      ∃ ζ : Set ((∀ i,A ((P.constraint 0).scope i))×ZMod p),
        CompatibleRelation (Relations.productOperation (fun i => w ((P.constraint 0).scope i)))
          (sumOperation (G := ZMod p) (k := k)) ζ ∧
        (P.constraint 0).relation⊂Prod.fst '' ζ ∧
        ∀ a,(a,0)∈ζ ↔ a∈(P.constraint 0).relation := by
  classical
  letI (x : X) : Nonempty (A x) := ⟨(hD x).1.choose⟩
  letI : Fintype (P.constraint 0).Index := (P.constraint 0).enumeration
  apply exists_prime_extension_of_minimal_linear_fibre
    (fun i => hw ((P.constraint 0).scope i)) hk (hP 0)
    (fun i => D ((P.constraint 0).scope i)) (fun i => hD ((P.constraint 0).scope i))
  · rintro ⟨t,ht,htD⟩
    obtain ⟨a,haD,ha⟩ := (P.constraint 0).exists_assignment_realizing_in_domains
      hinj D (fun x => (hD x).1) t htD
    have hsol : a∈P.Solutions := by
      intro j
      have hj : j=0 := Subsingleton.elim _ _
      subst j
      change (fun i => a ((P.constraint 0).scope i))∈(P.constraint 0).relation
      rwa [funext ha]
    have hmem : a∈P.restrictedSolutions D := ⟨hsol,haD⟩
    exact (Eq.to_iff (congrArg (fun S => a∈S) (hcr.constraint 0).unsatisfiable)).mp hmem
  · intro S hS hstrict
    obtain ⟨a,ha,haD⟩ := (hcr.constraint 0).weakened_solution
    have hs := ha.2 ((P.constraint 0).withRelation S) hS
      ((P.constraint 0).withRelation_weakerThan_of_strict hinj hstrict)
    exact ⟨fun i => a ((P.constraint 0).scope i),hs,fun i => haD _⟩

end ImpDichotomy.CSP.Heterogeneous
