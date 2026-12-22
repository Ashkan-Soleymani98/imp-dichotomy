import ImpDichotomy.CSP.FindEquationsNonlinked

/-! # Exact learned-image equality, zero coordinates and independent parameters -/

namespace ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins

open Algebra Relations ScopedInstance Heterogeneous

variable {n r : ℕ} {Q : Fin n→Type} {v : ∀ x,(Fin r→Q x)→Q x}
    (W : ∀ x,LinearWitness (v x))
    (query : CoordinateQuery W) (alphabet : CoordinateAlphabets W)

theorem completeIndependentPrefix_of_zero_coordinates (hzero : Fintype.card (Coordinate W)=0) :
    completeIndependentPrefix W query alphabet=emptyIndependentPrefix W := by
  have hlist : List.ofFn (fun j : CoordinateIndex W => j)=[] := by
    apply List.eq_nil_of_length_eq_zero
    simpa only [List.length_ofFn] using hzero
  rw [completeIndependentPrefix,hlist,runIndependentPrefix]

theorem learnCoordinateImage_of_zero_coordinates (hzero : Fintype.card (Coordinate W)=0) :
    learnCoordinateImage W query alphabet=
      if query ∅ 0 then some (emptyIndependentPrefix W) else none := by
  rw [learnCoordinateImage,completeIndependentPrefix_of_zero_coordinates W query alphabet hzero]

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    (q : ∀ x,OperationHom (B.operation x) (v x))

omit [Fintype D] [DecidableEq D] in
theorem independent_image_restriction_bijective (s : IndependentPrefixState W)
    (hinv : IndependentPrefixInvariant W B P q s) (hall : s.processed=Finset.univ) :
    Function.Bijective (fun t : solutionCoordinates B W q '' P.Solutions =>
      (fun j : s.independent => t.val j.val)) := by
  constructor
  · intro t u h
    obtain ⟨a,ha,hat⟩ := t.property
    obtain ⟨b,hb,hbu⟩ := u.property
    have hsame := hinv.determines a ha b hb (fun j hj =>
      (congrFun hat j).trans ((congrFun h ⟨j,hj⟩).trans (congrFun hbu j).symm))
    apply Subtype.ext
    funext j
    exact (congrFun hat j).symm.trans ((hsame j (hall.symm ▸ Finset.mem_univ j)).trans (congrFun hbu j))
  · intro u
    obtain ⟨a,ha,hprefix⟩ := hinv.independent u
    exact ⟨⟨solutionCoordinates B W q a,a,ha,rfl⟩,funext hprefix⟩

omit [Fintype D] [DecidableEq D] in
noncomputable def independentImageEquiv (s : IndependentPrefixState W)
    (hinv : IndependentPrefixInvariant W B P q s) (hall : s.processed=Finset.univ) :
    (solutionCoordinates B W q '' P.Solutions) ≃ PrefixValues W s.independent :=
  Equiv.ofBijective _ (independent_image_restriction_bijective W B P q s hinv hall)

omit [Fintype D] [DecidableEq D] in
theorem learnCoordinateImage_set_eq
    (hquery : ∀ T t,query T t=true ↔ HasCoordinateProjection W B P q T t)
    (complete : ∀ j z,z∈alphabet j)
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r) :
    {t | LearnedImageHolds W (learnCoordinateImage W query alphabet) t}=
      solutionCoordinates B W q '' P.Solutions := by
  ext t
  exact learnCoordinateImage_correct W query alphabet B P q hquery complete hP hr t

end ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins
