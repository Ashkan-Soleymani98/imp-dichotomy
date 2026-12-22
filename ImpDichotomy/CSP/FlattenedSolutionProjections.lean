import ImpDichotomy.CSP.LinearKernelCoordinateQueries
import ImpDichotomy.CSP.FiniteSumPrimeGraphs

/-!
# Actual solution projections used by FindEquationsNonlinked

A selected set of previously independent quotient coordinates is paired
with one more prime coordinate. The relation consists of actual original
solutions. Preservation gives sum closure; full projection onto the
previous coordinates then gives either the full relation or an actual
affine additive graph. Full projection is precisely the independence
invariant, rather than a premise asserting the desired equation.
-/

namespace ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins

open Algebra Relations ScopedInstance Heterogeneous
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D] {n m r : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    {Q : Fin n→Type} {v : ∀ x,(Fin r→Q x)→Q x}
    (W : ∀ x,LinearWitness (v x)) (q : ∀ x,OperationHom (B.operation x) (v x))

noncomputable def solutionCoordinates (a : ∀ x,(B.domains x : Set D)) :
    ∀ j,ZMod (prime W j) := flatten W (fun x => q x (a x))

noncomputable def solutionCoordinatesHom :
    OperationHom (productOperation (fun x => B.operation x))
      (sumOperation (G := ∀ j,ZMod (prime W j)) (k := r)) where
  toFun := solutionCoordinates B W q
  map_operation := by
    intro args
    change flatten W (fun x => q x (B.operation x (fun i => args i x))) = _
    simp_rw [(q _).map_operation]
    exact (flattenHom W).map_operation (fun i x => q x (args i x))

variable (S : Finset (Fin (Fintype.card (Coordinate W))))
    (last : Fin (Fintype.card (Coordinate W)))

abbrev PrefixValues := ∀ j : S,ZMod (prime W j.val)

noncomputable def coordinateProjectionHom :
    OperationHom (sumOperation (G := ∀ j,ZMod (prime W j)) (k := r))
      (sumOperation (G := PrefixValues W S × ZMod (prime W last)) (k := r)) where
  toFun t := (fun j => t j.val,t last)
  map_operation := by
    intro args
    apply Prod.ext
    · funext j
      simp only [sumOperation, Finset.sum_apply, Prod.fst_sum]
    · simp only [sumOperation, Finset.sum_apply, Prod.snd_sum]

def solutionProjection : Set (PrefixValues W S × ZMod (prime W last)) :=
  {z | ∃ a∈P.Solutions,
    (∀ j : S,solutionCoordinates B W q a j.val=z.1 j) ∧
      solutionCoordinates B W q a last=z.2}

omit [Fintype D] [DecidableEq D] in
theorem solutionProjection_closed (hP : P.PreservedBy (fun x => B.operation x)) :
    IsSubuniverse (sumOperation (G := PrefixValues W S × ZMod (prime W last)) (k := r))
      (solutionProjection B P W q S last) := by
  have h := (coordinateProjectionHom W S last).image_isSubuniverse
    ((solutionCoordinatesHom B W q).image_isSubuniverse (System.solutions_closed hP))
  have heq : coordinateProjectionHom W S last '' (solutionCoordinates B W q '' P.Solutions)=
      solutionProjection B P W q S last := by
    ext z
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,hz⟩
      exact ⟨a,ha,(congrFun (congrArg Prod.fst hz)),congrArg Prod.snd hz⟩
    · rintro ⟨a,ha,hprefix,hlast⟩
      exact ⟨solutionCoordinates B W q a,⟨a,ha,rfl⟩,Prod.ext (funext hprefix) hlast⟩
  exact heq ▸ h

omit [Fintype D] [DecidableEq D] in
theorem full_projection_iff_independent :
    PrimeAffine.FullFirstProjection (solutionProjection B P W q S last) ↔
      ∀ u : PrefixValues W S,∃ a∈P.Solutions,∀ j : S,solutionCoordinates B W q a j.val=u j := by
  constructor
  · intro h u
    obtain ⟨z,a,ha,hprefix,_⟩ := h u
    exact ⟨a,ha,hprefix⟩
  · intro h u
    obtain ⟨a,ha,hprefix⟩ := h u
    exact ⟨solutionCoordinates B W q a last,a,ha,hprefix,rfl⟩

omit [Fintype D] [DecidableEq D] in
theorem solutionProjection_full_or_affine_graph
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)
    (hind : ∀ u : PrefixValues W S,∃ a∈P.Solutions,
      ∀ j : S,solutionCoordinates B W q a j.val=u j) :
    solutionProjection B P W q S last=Set.univ ∨
      ∃ f : PrefixValues W S→+ZMod (prime W last),∃ b : ZMod (prime W last),
        ∀ u z,(u,z)∈solutionProjection B P W q S last ↔ z=f u+b := by
  classical
  letI : Fact (prime W last).Prime := ⟨prime_isPrime W last⟩
  letI (j : S) : NeZero (prime W j.val) := ⟨(prime_isPrime W j.val).ne_zero⟩
  by_cases hfull : solutionProjection B P W q S last=Set.univ
  · exact Or.inl hfull
  · exact Or.inr (PrimeAffine.exists_affine_graph_of_finite_sumClosed hr
      (solutionProjection_closed B P W q S last hP)
      ((full_projection_iff_independent B P W q S last).mpr hind) hfull)

noncomputable def projectionQuery (u : PrefixValues W S) (z : ZMod (prime W last)) :
    ∀ j,ZMod (prime W j) := by
  classical
  exact fun j => if hj : j∈S then u ⟨j,hj⟩ else
    if he : j=last then (by subst j; exact z) else 0

theorem projectionQuery_prefix (u : PrefixValues W S) (z : ZMod (prime W last)) (j : S) :
    projectionQuery W S last u z j.val=u j := by
  classical
  simp only [projectionQuery, dif_pos j.property]

theorem projectionQuery_last (hnew : last∉S) (u : PrefixValues W S) (z : ZMod (prime W last)) :
    projectionQuery W S last u z last=z := by
  classical
  simp only [projectionQuery, dif_neg hnew, ↓reduceDIte]

omit [Fintype D] [DecidableEq D] in
theorem selected_query_iff_projection (hnew : last∉S)
    (u : PrefixValues W S) (z : ZMod (prime W last)) :
    (∃ a∈P.Solutions,∀ j∈insert last S,
      solutionCoordinates B W q a j=projectionQuery W S last u z j) ↔
        (u,z)∈solutionProjection B P W q S last := by
  classical
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,?_,?_⟩
    · intro j
      exact (h j.val (Finset.mem_insert_of_mem j.property)).trans (projectionQuery_prefix W S last u z j)
    · exact (h last (Finset.mem_insert_self _ _)).trans (projectionQuery_last W S last hnew u z)
  · rintro ⟨a,ha,hprefix,hlast⟩
    refine ⟨a,ha,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with he|hj
    · subst j
      exact hlast.trans (projectionQuery_last W S last hnew u z).symm
    · exact (hprefix ⟨j,hj⟩).trans (projectionQuery_prefix W S last u z ⟨j,hj⟩).symm

end ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins
