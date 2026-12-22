import ImpDichotomy.CSP.FlattenedSolutionProjections
import ImpDichotomy.CSP.PrimeAffineLearning

/-!
# The executable equation learner with actual smaller-domain CheckTuple queries

For previous independent coordinates of the target characteristic, an
actual product chart reindexes them into the learner's finite prime-field
vector. Every oracle call pins precisely those original quotient
coordinates and the new coordinate to zero. Coefficients are justified by
preservation and full prefix projection, with no supplied affine equation.
-/

namespace ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins

open Algebra Relations ScopedInstance Heterogeneous AffineLearning

variable {D : Type} [Fintype D] [DecidableEq D] {n m r : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    {Q : Fin n→Type} {v : ∀ x,(Fin r→Q x)→Q x}
    (W : ∀ x,LinearWitness (v x)) (q : ∀ x,OperationHom (B.operation x) (v x))
    (S : Finset (Fin (Fintype.card (Coordinate W))))
    (last : Fin (Fintype.card (Coordinate W)))
    (hsame : ∀ j : S,prime W j.val=prime W last)

local instance : Fact (prime W last).Prime := ⟨prime_isPrime W last⟩

noncomputable def prefixChart : PrefixValues W S ≃+ (Fin (Fintype.card S)→ZMod (prime W last)) :=
  (AddEquiv.piCongrRight (fun j : S => (ZMod.ringEquivCongr (hsame j)).toAddEquiv)).trans {
    toFun := fun u i => u ((Fintype.equivFin S).symm i)
    invFun := fun u j => u (Fintype.equivFin S j)
    left_inv := fun u => funext (fun j => by simp)
    right_inv := fun u => funext (fun j => by simp)
    map_add' := fun _ _ => rfl
  }

noncomputable def projectionChart : (PrefixValues W S × ZMod (prime W last)) ≃+
    ((Fin (Fintype.card S)→ZMod (prime W last))×ZMod (prime W last)) :=
  (prefixChart W S last hsame).prodCongr (AddEquiv.refl _)

def uniformSolutionProjection : Set ((Fin (Fintype.card S)→ZMod (prime W last))×ZMod (prime W last)) :=
  projectionChart W S last hsame '' solutionProjection B P W q S last

omit [Fintype D] [DecidableEq D] in
theorem uniformSolutionProjection_mem (u : Fin (Fintype.card S)→ZMod (prime W last))
    (z : ZMod (prime W last)) :
    (u,z)∈uniformSolutionProjection B P W q S last hsame ↔
      ((prefixChart W S last hsame).symm u,z)∈solutionProjection B P W q S last := by
  constructor
  · rintro ⟨a,ha,h⟩
    have heq : a=((prefixChart W S last hsame).symm u,z) :=
      (projectionChart W S last hsame).injective
        (h.trans (by change (u,z)=((prefixChart W S last hsame)
          ((prefixChart W S last hsame).symm u),z); rw [AddEquiv.apply_symm_apply]))
    exact heq ▸ ha
  · intro h
    exact ⟨_,h,by change ((prefixChart W S last hsame)
      ((prefixChart W S last hsame).symm u),z)=(u,z); rw [AddEquiv.apply_symm_apply]⟩

omit [Fintype D] [DecidableEq D] in
theorem uniformSolutionProjection_closed (hP : P.PreservedBy (fun x => B.operation x)) :
    IsSubuniverse (sumOperation (G := (Fin (Fintype.card S)→ZMod (prime W last))×ZMod (prime W last)) (k := r))
      (uniformSolutionProjection B P W q S last hsame) := by
  let hom : OperationHom
      (sumOperation (G := PrefixValues W S × ZMod (prime W last)) (k := r))
      (sumOperation (G := (Fin (Fintype.card S)→ZMod (prime W last))×ZMod (prime W last)) (k := r)) := {
    toFun := projectionChart W S last hsame
    map_operation := fun args => map_sum (projectionChart W S last hsame) args Finset.univ
  }
  exact hom.image_isSubuniverse (solutionProjection_closed B P W q S last hP)

omit [Fintype D] [DecidableEq D] in
theorem uniformSolutionProjection_full
    (hind : ∀ u : PrefixValues W S,∃ a∈P.Solutions,
      ∀ j : S,solutionCoordinates B W q a j.val=u j) :
    PrimeAffine.FullFirstProjection (uniformSolutionProjection B P W q S last hsame) := by
  intro u
  obtain ⟨z,hz⟩ := (full_projection_iff_independent B P W q S last).mpr hind
    ((prefixChart W S last hsame).symm u)
  exact ⟨z,(uniformSolutionProjection_mem B P W q S last hsame u z).mpr hz⟩

noncomputable def projectionOracle (root : Fin n) (solve : ScopedInstance (Fin n) D→Bool)
    (u : Fin (Fintype.card S)→ZMod (prime W last)) : Bool :=
  checkTuple B P W q root solve (insert last S)
    (projectionQuery W S last ((prefixChart W S last hsame).symm u) 0)

noncomputable def learnProjection (root : Fin n) (solve : ScopedInstance (Fin n) D→Bool)
    (alphabet : List (ZMod (prime W last))) := by
  letI : Fact (prime W last).Prime := ⟨prime_isPrime W last⟩
  exact learnEquation alphabet (projectionOracle B P W q S last hsame root solve)

theorem exists_correct_learnProjection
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
    ∃ root,P.Occurs root ∧ ∀ u,
      (learnProjection B P W q S last hsame root solve alphabet).1.Holds u ↔
        (((prefixChart W S last hsame).symm u),0)∈solutionProjection B P W q S last := by
  classical
  letI : Fact (prime W last).Prime := ⟨prime_isPrime W last⟩
  obtain ⟨root,hroot,hcorrect,_⟩ := exists_correct_checkTuple_root B P W q hP
    (by omega) hcycle hw hnf hnl hq solve hIH
  have horacle (u) : projectionOracle B P W q S last hsame root solve u=true ↔
      u∈PrimeAffine.zeroSection (uniformSolutionProjection B P W q S last hsame) := by
    exact (hcorrect _ _).trans ((selected_query_iff_projection B P W q S last hnew _ _).trans
      (uniformSolutionProjection_mem B P W q S last hsame u 0).symm)
  have hid : IsIdempotent (sumOperation
      (G := (Fin (Fintype.card S)→ZMod (prime W last))×ZMod (prime W last)) (k := r)) := by
    have hlocal := (flattenHom W).idempotent_of_surjective (flatten W).surjective (by
      intro a; funext x; exact (q x).idempotent_of_surjective (hq x)
        (restrictedOperation_idempotent (B.closed x) hw) (a x))
    have hlast (z : ZMod (prime W last)) : sumOperation (k := r) (fun _ => z)=z := by
      have h := congrFun (hlocal (Pi.single last z)) last
      simpa only [sumOperation,Finset.sum_apply,Pi.single_eq_same] using h
    intro a
    apply Prod.ext
    · funext i
      simpa only [sumOperation,Prod.fst_sum,Finset.sum_apply] using hlast (a.1 i)
    · simpa only [sumOperation,Prod.snd_sum] using hlast a.2
  refine ⟨root,hroot,?_⟩
  intro u
  exact (PrimeAffine.learn_prime_extension_correct hr hid
    (uniformSolutionProjection_closed B P W q S last hsame hP)
    (uniformSolutionProjection_full B P W q S last hsame hind) alphabet complete
    (projectionOracle B P W q S last hsame root solve) horacle u).trans
      (uniformSolutionProjection_mem B P W q S last hsame u 0)

theorem learnProjection_calls_le
    (root : Fin n) (solve : ScopedInstance (Fin n) D→Bool)
    (alphabet : List (ZMod (prime W last))) (complete : ∀ z,z∈alphabet)
    (hlen : alphabet.length=prime W last) :
    (learnProjection B P W q S last hsame root solve alphabet).2≤
      prime W last * Fintype.card S+1 := by
  letI : Fact (prime W last).Prime := ⟨prime_isPrime W last⟩
  exact PrimeAffine.learn_prime_extension_calls_le alphabet complete hlen _

end ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins
