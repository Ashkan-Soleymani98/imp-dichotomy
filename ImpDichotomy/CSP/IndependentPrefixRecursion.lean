import ImpDichotomy.CSP.IndependentPrefixInvariant

/-!
# Finite independent-prefix recursion with exact solution-image output

The recursion processes the literal list of all flattened coordinates.
Its initial empty-pin query detects an empty solution set. Otherwise the
empty independent prefix is certified from that actual query, and every
later independence and learned-equation invariant is proved by induction.
-/

namespace ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins

open Algebra Relations ScopedInstance Heterogeneous AffineLearning

variable {n r : ℕ} {Q : Fin n→Type} {v : ∀ x,(Fin r→Q x)→Q x}
    (W : ∀ x,LinearWitness (v x))

def emptyIndependentPrefix : IndependentPrefixState W := ⟨∅,∅,[]⟩

noncomputable def runIndependentPrefix (query : CoordinateQuery W) (alphabet : CoordinateAlphabets W) :
    List (CoordinateIndex W)→IndependentPrefixState W→IndependentPrefixState W
  | [],s => s
  | j::rest,s => runIndependentPrefix query alphabet rest (advanceIndependentPrefix W query alphabet j s)

noncomputable def completeIndependentPrefix (query : CoordinateQuery W) (alphabet : CoordinateAlphabets W) :
    IndependentPrefixState W :=
  runIndependentPrefix W query alphabet (List.ofFn (fun j : CoordinateIndex W => j)) (emptyIndependentPrefix W)

noncomputable def learnCoordinateImage (query : CoordinateQuery W) (alphabet : CoordinateAlphabets W) :
    Option (IndependentPrefixState W) :=
  if query ∅ 0 then some (completeIndependentPrefix W query alphabet) else none

noncomputable def LearnedImageHolds (output : Option (IndependentPrefixState W)) (t : CoordinateValues W) : Prop :=
  match output with
  | none => False
  | some s => s.Holds W t

variable (query : CoordinateQuery W) (alphabet : CoordinateAlphabets W)

theorem runIndependentPrefix_processed (js : List (CoordinateIndex W)) (s : IndependentPrefixState W) :
    (runIndependentPrefix W query alphabet js s).processed=s.processed∪js.toFinset := by
  classical
  induction js generalizing s with
  | nil => simp only [runIndependentPrefix,List.toFinset_nil,Finset.union_empty]
  | cons j rest ih =>
    rw [runIndependentPrefix,ih,advanceIndependentPrefix_processed,List.toFinset_cons]
    ext i
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto

theorem completeIndependentPrefix_processed :
    (completeIndependentPrefix W query alphabet).processed=Finset.univ := by
  classical
  rw [completeIndependentPrefix,runIndependentPrefix_processed]
  apply Finset.eq_univ_iff_forall.mpr
  intro j
  exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩))

theorem runIndependentPrefix_equations_length (js : List (CoordinateIndex W)) (s : IndependentPrefixState W) :
    (runIndependentPrefix W query alphabet js s).equations.length≤s.equations.length+js.length := by
  induction js generalizing s with
  | nil => exact Nat.le_refl _
  | cons j rest ih =>
    have h := ih (advanceIndependentPrefix W query alphabet j s)
    have hstep := advanceIndependentPrefix_equations_length W query alphabet j s
    change (runIndependentPrefix W query alphabet rest
      (advanceIndependentPrefix W query alphabet j s)).equations.length≤s.equations.length+(j::rest).length
    rw [List.length_cons]
    omega

theorem completeIndependentPrefix_equations_length :
    (completeIndependentPrefix W query alphabet).equations.length≤Fintype.card (Coordinate W) := by
  have h := runIndependentPrefix_equations_length W query alphabet
    (List.ofFn (fun j : CoordinateIndex W => j)) (emptyIndependentPrefix W)
  simpa only [emptyIndependentPrefix,List.length_nil,List.length_ofFn,Nat.zero_add] using h

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    (q : ∀ x,OperationHom (B.operation x) (v x))

omit [Fintype D] [DecidableEq D] in
theorem emptyIndependentPrefix_invariant (hsat : P.Solutions.Nonempty) :
    IndependentPrefixInvariant W B P q (emptyIndependentPrefix W) := by
  obtain ⟨a,ha⟩ := hsat
  refine ⟨Finset.Subset.refl _,?_,?_,?_⟩
  · intro u
    exact ⟨a,ha,fun j => False.elim (Finset.notMem_empty _ j.property)⟩
  · intro a ha b hb hsame j hj
    exact False.elim (Finset.notMem_empty _ hj)
  · intro t
    constructor
    · intro _
      exact ⟨a,ha,fun j hj => False.elim (Finset.notMem_empty _ hj)⟩
    · intro _ e he
      exact False.elim (List.not_mem_nil he)

variable (hquery : ∀ T t,query T t=true ↔ HasCoordinateProjection W B P q T t)
    (complete : ∀ j z,z∈alphabet j)
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)

include hquery complete hP hr in
omit [Fintype D] [DecidableEq D] in
theorem runIndependentPrefix_invariant (js : List (CoordinateIndex W)) (s : IndependentPrefixState W)
    (hs : IndependentPrefixInvariant W B P q s) :
    IndependentPrefixInvariant W B P q (runIndependentPrefix W query alphabet js s) := by
  induction js generalizing s with
  | nil => exact hs
  | cons j rest ih =>
    exact ih _ (advanceIndependentPrefix_invariant W query alphabet B P q hquery complete hP hr j s hs)

include hquery in
omit [Fintype D] [DecidableEq D] in
theorem empty_query_true_iff : query ∅ 0=true ↔ P.Solutions.Nonempty := by
  rw [hquery]
  constructor
  · rintro ⟨a,ha,_⟩; exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,ha,fun j hj => False.elim (Finset.notMem_empty _ hj)⟩

include hquery complete hP hr in
omit [Fintype D] [DecidableEq D] in
theorem learnCoordinateImage_correct (t : CoordinateValues W) :
    LearnedImageHolds W (learnCoordinateImage W query alphabet) t ↔
      t∈solutionCoordinates B W q '' P.Solutions := by
  classical
  by_cases ht : query ∅ 0=true
  · have hinv := runIndependentPrefix_invariant W query alphabet B P q hquery complete hP hr
      (List.ofFn (fun j : CoordinateIndex W => j)) (emptyIndependentPrefix W)
      (emptyIndependentPrefix_invariant W B P q ((empty_query_true_iff W query B P q hquery).mp ht))
    have heq := hinv.exact t
    change (completeIndependentPrefix W query alphabet).Holds W t ↔
      HasCoordinateProjection W B P q (completeIndependentPrefix W query alphabet).processed t at heq
    rw [completeIndependentPrefix_processed W query alphabet] at heq
    rw [learnCoordinateImage,if_pos ht]
    change (completeIndependentPrefix W query alphabet).Holds W t ↔ _
    refine heq.trans ?_
    constructor
    · rintro ⟨a,ha,h⟩
      exact ⟨a,ha,funext (fun j => h j (Finset.mem_univ _))⟩
    · rintro ⟨a,ha,h⟩
      exact ⟨a,ha,fun j _ => congrFun h j⟩
  · rw [learnCoordinateImage,if_neg ht]
    change False ↔ _
    constructor
    · exact False.elim
    · rintro ⟨a,ha,_⟩
      exact ht ((empty_query_true_iff W query B P q hquery).mpr ⟨a,ha⟩)

include hquery in
omit [Fintype D] [DecidableEq D] in
theorem learnCoordinateImage_none_iff : learnCoordinateImage W query alphabet=none ↔ ¬P.Solutions.Nonempty := by
  classical
  rw [learnCoordinateImage]
  split_ifs with h
  · exact iff_of_false (by simp) (fun hnot => hnot ((empty_query_true_iff W query B P q hquery).mp h))
  · exact iff_of_true rfl (fun hsat => h ((empty_query_true_iff W query B P q hquery).mpr hsat))

include hquery complete hP hr in
omit [Fintype D] [DecidableEq D] in
theorem learnCoordinateImage_some_invariant (s : IndependentPrefixState W)
    (hs : learnCoordinateImage W query alphabet=some s) :
    IndependentPrefixInvariant W B P q s ∧ s.processed=Finset.univ ∧
      s.equations.length≤Fintype.card (Coordinate W) := by
  classical
  unfold learnCoordinateImage at hs
  split_ifs at hs with h
  · have heq : completeIndependentPrefix W query alphabet=s := Option.some.inj hs
    subst s
    exact ⟨runIndependentPrefix_invariant W query alphabet B P q hquery complete hP hr _ _
        (emptyIndependentPrefix_invariant W B P q ((empty_query_true_iff W query B P q hquery).mp h)),
      completeIndependentPrefix_processed W query alphabet,completeIndependentPrefix_equations_length W query alphabet⟩

end ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins
