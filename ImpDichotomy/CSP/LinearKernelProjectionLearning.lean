import ImpDichotomy.CSP.MixedPrimeProjectionFiltering

/-!
# FindEquationsNonlinked projection on the actual least linear quotients

This final adapter obtains all quotient maps and product charts from the
actual linear kernels. The only supplied recursive procedure is correct
on closed instances with strictly smaller maximum domain size. Previously
independent coordinates may have arbitrary prime characteristics.
-/

namespace ImpDichotomy.CSP.HeterogeneousAffine.LinearKernelCoordinates

open Algebra Relations ScopedInstance Heterogeneous CoordinatePins AffineLearning

variable {D : Type} [Fintype D] [DecidableEq D] {n m r : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    (hne : ∀ x,(B.domains x).Nonempty) (hr : 2≤r)
    (S : Finset (Fin (Fintype.card (Coordinate (witness B hne hr)))))
    (last : Fin (Fintype.card (Coordinate (witness B hne hr))))

local instance : Fact (prime (witness B hne hr) last).Prime :=
  ⟨prime_isPrime (witness B hne hr) last⟩

theorem exists_correct_actual_kernel_projection_learner
    (hnew : last∉S) (hP : P.PreservedBy (fun x => B.operation x))
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (hnf : ¬P.toScoped.IsFragmented) (hnl : ¬P.IsLinked)
    (hind : ∀ u : PrefixValues (witness B hne hr) S,∃ a∈P.Solutions,
      ∀ j : S,solutionCoordinates B (witness B hne hr) (quotient B) a j.val=u j)
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ R : ScopedInstance (Fin n) D,R.maxDomainSize<P.toScoped.maxDomainSize →
      (∀ y,IsSubuniverse w (R.domains y : Set D)) →
      (∀ C∈R.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) →
      (solve R=true ↔ R.Solutions.Nonempty))
    (alphabet : List (ZMod (prime (witness B hne hr) last))) (complete : ∀ z,z∈alphabet) :
    ∃ root,P.Occurs root ∧ ∀ u : PrefixValues (witness B hne hr) S,
      (learnedMixedProjection B P (witness B hne hr) (quotient B) S last root solve alphabet).1.Holds
        (prefixChart (witness B hne hr) (matchingPrefix (witness B hne hr) S last) last
          (matchingPrefix_same (witness B hne hr) S last)
          (restrictPrefix (witness B hne hr) S last u)) ↔
      (u,0)∈solutionProjection B P (witness B hne hr) (quotient B) S last := by
  exact exists_correct_learnedMixedProjection B P (witness B hne hr) (quotient B) S last
    hnew hP hr hcycle hw hnf hnl (quotient_surjective B) hind solve hIH alphabet complete

theorem actual_kernel_projection_learner_calls_le
    (root : Fin n) (solve : ScopedInstance (Fin n) D→Bool)
    (alphabet : List (ZMod (prime (witness B hne hr) last))) (complete : ∀ z,z∈alphabet)
    (hlen : alphabet.length=prime (witness B hne hr) last) :
    (learnedMixedProjection B P (witness B hne hr) (quotient B) S last root solve alphabet).2≤
      prime (witness B hne hr) last * S.card+1 :=
  learnedMixedProjection_calls_le B P (witness B hne hr) (quotient B) S last
    root solve alphabet complete hlen

end ImpDichotomy.CSP.HeterogeneousAffine.LinearKernelCoordinates
