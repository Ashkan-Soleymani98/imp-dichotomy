import ImpDichotomy.CSP.LinearKernelProjectionLearning

/-!
# Learning a full prime projection, including nonzero constant graphs

The last coordinate is included in the learner's vector. Thus an empty
zero section of a nonempty affine graph does not lose its constant term.
The equation is derived from the actual full-or-affine-graph theorem.
-/

namespace ImpDichotomy.CSP.PrimeAffine

open Algebra AffineLearning
open scoped BigOperators

variable {p h k : ℕ} [Fact p.Prime]

theorem linearValue_cons (c u : Fin h→ZMod p) (z : ZMod p) :
    linearValue (Fin.cons 1 (fun i => -c i)) (Fin.cons z u)=z-linearValue c u := by
  rw [linearValue,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,one_mul,neg_mul,Finset.sum_neg_distrib]
  simp only [linearValue,sub_eq_add_neg]

theorem exists_coefficients_of_full_prime_projection
    (hk : 2≤k) {R : Set ((Fin h→ZMod p)×ZMod p)}
    (hR : IsSubuniverse (sumOperation (G := (Fin h→ZMod p)×ZMod p) (k := k)) R)
    (hproj : FullFirstProjection R) :
    ∃ c : Fin (h+1)→ZMod p,∃ b : ZMod p,
      ∀ u z,(u,z)∈R ↔ linearValue c (Fin.cons z u)=b := by
  classical
  by_cases hfull : R=Set.univ
  · refine ⟨0,0,?_⟩
    intro u z
    simp only [hfull,Set.mem_univ,linearValue,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
  · obtain ⟨f,b,hgraph⟩ := exists_affine_graph_of_finite_sumClosed hk hR hproj hfull
    refine ⟨Fin.cons 1 (fun i => -additiveCoefficients f i),b,?_⟩
    intro u z
    rw [hgraph,linearValue_cons,←additive_eq_linearValue]
    constructor <;> intro h <;> linear_combination h

theorem learn_full_prime_projection_correct
    (hk : 2≤k) {R : Set ((Fin h→ZMod p)×ZMod p)}
    (hR : IsSubuniverse (sumOperation (G := (Fin h→ZMod p)×ZMod p) (k := k)) R)
    (hproj : FullFirstProjection R)
    (alphabet : List (ZMod p)) (complete : ∀ z,z∈alphabet)
    (oracle : (Fin (h+1)→ZMod p)→Bool)
    (horacle : ∀ u,oracle u=true ↔ (Fin.tail u,u 0)∈R)
    (u : Fin h→ZMod p) (z : ZMod p) :
    (learnEquation alphabet oracle).1.Holds (Fin.cons z u) ↔ (u,z)∈R := by
  obtain ⟨c,b,heq⟩ := exists_coefficients_of_full_prime_projection hk hR hproj
  have hcorrect (u) : oracle u=true ↔ linearValue c u=b := by
    exact (horacle u).trans ((heq (Fin.tail u) (u 0)).trans (by rw [Fin.cons_self_tail]))
  exact (learnEquation_correct alphabet complete oracle c b hcorrect _).trans (heq u z).symm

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

local instance : Fact (prime W last).Prime := ⟨prime_isPrime W last⟩

noncomputable def fullProjectionOracle
    (query : Finset (Fin (Fintype.card (Coordinate W)))→(∀ j,ZMod (prime W j))→Bool)
    (u : Fin (Fintype.card (matchingPrefix W S last)+1)→ZMod (prime W last)) : Bool :=
  query (insert last (matchingPrefix W S last))
    (projectionQuery W (matchingPrefix W S last) last
      ((prefixChart W (matchingPrefix W S last) last (matchingPrefix_same W S last)).symm (Fin.tail u)) (u 0))

noncomputable def learnFullProjection
    (query : Finset (Fin (Fintype.card (Coordinate W)))→(∀ j,ZMod (prime W j))→Bool)
    (alphabet : List (ZMod (prime W last))) :=
  learnEquation alphabet (fullProjectionOracle W S last query)

noncomputable def fullProjectionVector (u : PrefixValues W S) (z : ZMod (prime W last)) :
    Fin (Fintype.card (matchingPrefix W S last)+1)→ZMod (prime W last) :=
  Fin.cons z (prefixChart W (matchingPrefix W S last) last (matchingPrefix_same W S last)
    (restrictPrefix W S last u))

omit [Fintype D] [DecidableEq D] in
theorem learnFullProjection_correct
    (query : Finset (Fin (Fintype.card (Coordinate W)))→(∀ j,ZMod (prime W j))→Bool)
    (hquery : ∀ T t,query T t=true ↔
      ∃ a∈P.Solutions,∀ j∈T,solutionCoordinates B W q a j=t j)
    (hnew : last∉S) (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)
    (hind : ∀ u : PrefixValues W S,∃ a∈P.Solutions,
      ∀ j : S,solutionCoordinates B W q a j.val=u j)
    (alphabet : List (ZMod (prime W last))) (complete : ∀ z,z∈alphabet)
    (u : PrefixValues W S) (z : ZMod (prime W last)) :
    (learnFullProjection W S last query alphabet).1.Holds (fullProjectionVector W S last u z) ↔
      (u,z)∈solutionProjection B P W q S last := by
  have horacle (t) : fullProjectionOracle W S last query t=true ↔
      (Fin.tail t,t 0)∈uniformSolutionProjection B P W q (matchingPrefix W S last) last
        (matchingPrefix_same W S last) := by
    exact (hquery _ _).trans ((selected_query_iff_projection B P W q
      (matchingPrefix W S last) last (fun h => hnew (matchingPrefix_subset W S last h)) _ _).trans
        (uniformSolutionProjection_mem B P W q (matchingPrefix W S last) last
          (matchingPrefix_same W S last) (Fin.tail t) (t 0)).symm)
  have h := PrimeAffine.learn_full_prime_projection_correct hr
    (uniformSolutionProjection_closed B P W q (matchingPrefix W S last) last
      (matchingPrefix_same W S last) hP)
    (uniformSolutionProjection_full B P W q (matchingPrefix W S last) last
      (matchingPrefix_same W S last) (matchingPrefix_independent B P W q S last hind))
    alphabet complete (fullProjectionOracle W S last query) horacle
      (prefixChart W (matchingPrefix W S last) last (matchingPrefix_same W S last)
        (restrictPrefix W S last u)) z
  refine h.trans ?_
  rw [uniformSolutionProjection_mem,AddEquiv.symm_apply_apply]
  exact (solutionProjection_matching_iff B P W q S last hP hr hind u z).symm

end ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins
