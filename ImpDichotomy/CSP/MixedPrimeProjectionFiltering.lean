import ImpDichotomy.CSP.NonlinkedProjectionLearning

/-!
# Removing other characteristics from the actual projection learner

The previously independent coordinates may have different primes. The
actual affine-graph functional vanishes on coordinates of another prime.
Consequently filtering to the new coordinate's characteristic preserves
the exact original solution projection, and the checked prime learner
still decides its zero section.
-/

namespace ImpDichotomy.CSP.PrimeAffine

open scoped BigOperators

theorem additive_eq_of_matching_coordinates {I : Type} [Fintype I] [DecidableEq I]
    (primes : I→ℕ) (hprimes : ∀ i,(primes i).Prime) {p : ℕ} [Fact p.Prime]
    (f : (∀ i,ZMod (primes i))→+ZMod p) (a b : ∀ i,ZMod (primes i))
    (h : ∀ i,primes i=p → a i=b i) : f a=f b := by
  have hdecomp (u : ∀ i,ZMod (primes i)) :
      f u=∑ i,f (Pi.single i (u i)) := by
    have hu : u=∑ i,Pi.single i (u i) := by funext j; simp
    conv_lhs => rw [hu]
    exact map_sum f _ _
  rw [hdecomp a,hdecomp b]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : primes i=p
  · rw [h i hi]
  · letI : Fact (primes i).Prime := ⟨hprimes i⟩
    have hz := prime_hom_eq_zero_of_ne
      (f.comp (AddMonoidHom.single (fun j => ZMod (primes j)) i)) hi
    exact (congrFun (congrArg DFunLike.coe hz) (a i)).trans
      (congrFun (congrArg DFunLike.coe hz) (b i)).symm

end ImpDichotomy.CSP.PrimeAffine

namespace ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins

open Algebra Relations ScopedInstance Heterogeneous AffineLearning

variable {D : Type} [Fintype D] [DecidableEq D] {n m r : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    {Q : Fin n→Type} {v : ∀ x,(Fin r→Q x)→Q x}
    (W : ∀ x,LinearWitness (v x)) (q : ∀ x,OperationHom (B.operation x) (v x))
    (S : Finset (Fin (Fintype.card (Coordinate W))))
    (last : Fin (Fintype.card (Coordinate W)))

omit [Fintype D] [DecidableEq D] in
theorem solutionProjection_matching_invariant
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)
    (hind : ∀ u : PrefixValues W S,∃ a∈P.Solutions,
      ∀ j : S,solutionCoordinates B W q a j.val=u j)
    (u v : PrefixValues W S)
    (hmatch : ∀ j : S,prime W j.val=prime W last → u j=v j)
    (z : ZMod (prime W last)) :
    (u,z)∈solutionProjection B P W q S last ↔ (v,z)∈solutionProjection B P W q S last := by
  classical
  rcases solutionProjection_full_or_affine_graph B P W q S last hP hr hind with hfull|⟨f,b,hgraph⟩
  · simp only [hfull,Set.mem_univ]
  · letI : Fact (prime W last).Prime := ⟨prime_isPrime W last⟩
    have heq := PrimeAffine.additive_eq_of_matching_coordinates
      (fun j : S => prime W j.val) (fun j => prime_isPrime W j.val) f u v hmatch
    rw [hgraph,hgraph,heq]

noncomputable def matchingPrefix : Finset (Fin (Fintype.card (Coordinate W))) := by
  classical
  exact S.filter (fun j => prime W j=prime W last)

theorem matchingPrefix_subset : matchingPrefix W S last⊆S := Finset.filter_subset _ _

theorem matchingPrefix_same (j : matchingPrefix W S last) : prime W j.val=prime W last :=
  (Finset.mem_filter.mp j.property).2

noncomputable def restrictPrefix (u : PrefixValues W S) : PrefixValues W (matchingPrefix W S last) :=
  fun j => u ⟨j.val,matchingPrefix_subset W S last j.property⟩

noncomputable def extendMatchingPrefix (u : PrefixValues W (matchingPrefix W S last)) :
    PrefixValues W S := by
  classical
  exact fun j => if hj : prime W j.val=prime W last then
    u ⟨j.val,Finset.mem_filter.mpr ⟨j.property,hj⟩⟩ else 0

theorem restrict_extendMatchingPrefix (u : PrefixValues W (matchingPrefix W S last)) :
    restrictPrefix W S last (extendMatchingPrefix W S last u)=u := by
  classical
  funext j
  simp only [restrictPrefix,extendMatchingPrefix,dif_pos (matchingPrefix_same W S last j)]

omit [Fintype D] [DecidableEq D] in
theorem matchingPrefix_independent
    (hind : ∀ u : PrefixValues W S,∃ a∈P.Solutions,
      ∀ j : S,solutionCoordinates B W q a j.val=u j) :
    ∀ u : PrefixValues W (matchingPrefix W S last),∃ a∈P.Solutions,
      ∀ j : matchingPrefix W S last,solutionCoordinates B W q a j.val=u j := by
  intro u
  obtain ⟨a,ha,hprefix⟩ := hind (extendMatchingPrefix W S last u)
  refine ⟨a,ha,?_⟩
  intro j
  exact (hprefix ⟨j.val,matchingPrefix_subset W S last j.property⟩).trans
    (congrFun (restrict_extendMatchingPrefix W S last u) j)

omit [Fintype D] [DecidableEq D] in
theorem solutionProjection_matching_iff
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)
    (hind : ∀ u : PrefixValues W S,∃ a∈P.Solutions,
      ∀ j : S,solutionCoordinates B W q a j.val=u j)
    (u : PrefixValues W S) (z : ZMod (prime W last)) :
    (u,z)∈solutionProjection B P W q S last ↔
      (restrictPrefix W S last u,z)∈solutionProjection B P W q (matchingPrefix W S last) last := by
  constructor
  · rintro ⟨a,ha,hprefix,hlast⟩
    exact ⟨a,ha,fun j => hprefix ⟨j.val,matchingPrefix_subset W S last j.property⟩,hlast⟩
  · rintro ⟨a,ha,hprefix,hlast⟩
    let v : PrefixValues W S := fun j => solutionCoordinates B W q a j.val
    have hmem : (v,z)∈solutionProjection B P W q S last := ⟨a,ha,fun _ => rfl,hlast⟩
    exact (solutionProjection_matching_invariant B P W q S last hP hr hind v u (by
      intro j hj
      exact hprefix ⟨j.val,Finset.mem_filter.mpr ⟨j.property,hj⟩⟩) z).mp hmem

noncomputable def learnedMixedProjection (root : Fin n) (solve : ScopedInstance (Fin n) D→Bool)
    (alphabet : List (ZMod (prime W last))) :=
  learnProjection B P W q (matchingPrefix W S last) last
    (matchingPrefix_same W S last) root solve alphabet

local instance : Fact (prime W last).Prime := ⟨prime_isPrime W last⟩

theorem exists_correct_learnedMixedProjection
    (hnew : last∉S) (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsIdempotent w)
    (hnf : ¬P.toScoped.IsFragmented) (hnl : ¬P.IsLinked)
    (hq : ∀ x,Function.Surjective (q x))
    (hind : ∀ u : PrefixValues W S,∃ a∈P.Solutions,
      ∀ j : S,solutionCoordinates B W q a j.val=u j)
    (solve : ScopedInstance (Fin n) D→Bool)
    (hIH : ∀ R : ScopedInstance (Fin n) D,R.maxDomainSize<P.toScoped.maxDomainSize →
      (∀ y,IsSubuniverse w (R.domains y : Set D)) →
      (∀ C∈R.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope→D))) →
      (solve R=true ↔ R.Solutions.Nonempty))
    (alphabet : List (ZMod (prime W last))) (complete : ∀ z,z∈alphabet) :
    ∃ root,P.Occurs root ∧ ∀ u : PrefixValues W S,
      (learnedMixedProjection B P W q S last root solve alphabet).1.Holds
        (prefixChart W (matchingPrefix W S last) last (matchingPrefix_same W S last)
          (restrictPrefix W S last u)) ↔ (u,0)∈solutionProjection B P W q S last := by
  obtain ⟨root,hroot,hcorrect⟩ := exists_correct_learnProjection B P W q
    (matchingPrefix W S last) last (matchingPrefix_same W S last)
    (fun h => hnew (matchingPrefix_subset W S last h)) hP hr hcycle hw hnf hnl hq
    (matchingPrefix_independent B P W q S last hind) solve hIH alphabet complete
  refine ⟨root,hroot,?_⟩
  intro u
  have h := hcorrect (prefixChart W (matchingPrefix W S last) last
    (matchingPrefix_same W S last) (restrictPrefix W S last u))
  rw [AddEquiv.symm_apply_apply] at h
  exact h.trans (solutionProjection_matching_iff B P W q S last hP hr hind u 0).symm

theorem learnedMixedProjection_calls_le
    (root : Fin n) (solve : ScopedInstance (Fin n) D→Bool)
    (alphabet : List (ZMod (prime W last))) (complete : ∀ z,z∈alphabet)
    (hlen : alphabet.length=prime W last) :
    (learnedMixedProjection B P W q S last root solve alphabet).2≤prime W last * S.card+1 := by
  have h := learnProjection_calls_le B P W q (matchingPrefix W S last) last
    (matchingPrefix_same W S last) root solve alphabet complete hlen
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by
    simpa only [Fintype.card_coe] using Finset.card_le_card (matchingPrefix_subset W S last))) _)

end ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins
