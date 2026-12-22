import ImpDichotomy.CSP.SingleCrucialPrimeExtensions
import ImpDichotomy.CSP.CrucialLinearOneConsistency
import ImpDichotomy.CSP.ExpandedCoverPrimeExtensions
import ImpDichotomy.CSP.NativeOneStepCriticalityCorollary
import ImpDichotomy.CSP.NativeCoverIrreducibility

/-! # Actual source 9.15 from the connected-cover and criticality induction

The one-constraint branch constructs a separating prime character of the
actual linear quotient. In every other case cruciality gives the needed
one-consistency, the precise 9.8 bound gives literal fork data, and 9.6
gives the actual linked connected cover when the original is disconnected.
Its prime extension is transported to an original constraint.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations AlgebraicReductions ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n m r : ℕ}
    {w : (Fin r→D)→D} {A B : ClosedDomains (X := Fin n) w}
    {P : System (Fin n) (fun x => (A.domains x : Set D)) m}
    [∀ j,DecidableEq (P.constraint j).Index]

theorem exists_prime_extension_of_linear_crucial_induction
    (hmin : IsMinimalReductionOfType P.toScoped .linear A B)
    (hproper : IsProperReduction P.toScoped A B)
    (hBne : ∀ x,(B.domains x).Nonempty)
    (hP : P.PreservedBy (fun x => A.operation x))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3≤r)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible) (hlinked : P.IsLinked)
    (hcr : P.IsCrucial (fun x => A.operation x) (fun x => A.relative B x))
    (hsub : IsSubdirectRelation (P.solutionsAfterAllWeakenings (fun x => A.operation x)))
    (h98 : SmallerStrategyCriticalityIH w (DomainProfile.domainRank P.toScoped.vars A.domains+1))
    (h96 : EarlierConnectedCoverIH w (DomainProfile.domainRank P.toScoped.vars A.domains)) :
    ∃ selected : Fin m,∃ p : ℕ,p.Prime ∧
      IsIdempotent (sumOperation (G := ZMod p) (k := r)) ∧
      ∃ ζ : Set ((∀ i,(A.domains ((P.constraint selected).scope i) : Set D))×ZMod p),
        CompatibleRelation (Relations.productOperation (fun i => A.operation ((P.constraint selected).scope i)))
          (sumOperation (G := ZMod p) (k := r)) ζ ∧
        (P.constraint selected).relation⊂Prod.fst '' ζ ∧
        ∀ a,(a,0)∈ζ ↔ a∈(P.constraint selected).relation := by
  classical
  have hAne (x : Fin n) : (A.domains x).Nonempty := by
    obtain ⟨a,ha⟩ := hBne x
    exact ⟨a,hmin.1.1 x ha⟩
  letI (x : Fin n) : Nonempty (A.domains x : Set D) := ⟨⟨(hAne x).choose,(hAne x).choose_spec⟩⟩
  have hDmin (x : Fin n) : IsMinimalNonemptySubuniverseOf
      (IsLinearSubuniverse (A.operation x)) (A.relative B x) := hmin.2 x (Finset.mem_univ _)
  have hspecial (x : Fin n) := restrictedOperation_isSpecialWeakNearUnanimity (A.closed x) hw
  by_cases hm : m=1
  · subst m
    exact ⟨0,hcr.exists_prime_extension_of_single_constraint
      (fun x => A.relative B x) hDmin hP (hinj 0) (fun x => (hspecial x).1.1) hr⟩
  · have hmultiple : 2 ≤ m := by
      obtain ⟨j⟩ := hcr.nonempty
      have hj := j.isLt
      omega
    have hone := hcr.linear_oneConsistent_of_multiple hmultiple (by omega) hDmin
      (fun x => (hmin.1.2 x (Finset.mem_univ _)).1) hP hinj
      (fun j => System.subdirect_of_pathCycle hcycle j)
    have hrank := hmin.domainRank_lt hproper hw (by omega)
    let F := h98.oneStep A B P hinj hP .linear hmin hproper (by omega) hBne hone hcycle hirr hcr
    by_cases hconnected : F.IsConnected
    · let selected := Classical.choice hcr.nonempty
      exact ⟨selected,F.exists_prime_constraint_extension_of_linked_including_nullary
        hcycle hconnected hlinked selected hspecial hr⟩
    · obtain ⟨C,_,⟨selection⟩⟩ := h96 A B P hinj hP .linear hmin hproper
        (Nat.le_refl _) hBne hone hcycle hirr hcr F hconnected
      exact C.covering.exists_original_prime_extension_of_selection
        (C.covering.path_cycle hinj hcycle) selection hinj
        (fun j => (hcr.constraint j).no_dummy) hsub hspecial hr

end ImpDichotomy.CSP.Heterogeneous
