import ImpDichotomy.CSP.FullPrimeProjectionLearning

/-!
# Literal steps of the independent-coordinate equation construction

The finite state stores actual learner outputs. Fullness is tested in the
fiber over the zero prefix: a proper affine graph has exactly one point
there, while a full extension has all prime-field values.
-/

namespace ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins

open Algebra Relations ScopedInstance Heterogeneous AffineLearning

variable {n r : ℕ} {Q : Fin n→Type} {v : ∀ x,(Fin r→Q x)→Q x}
    (W : ∀ x,LinearWitness (v x))

abbrev CoordinateIndex := Fin (Fintype.card (Coordinate W))
abbrev CoordinateValues := ∀ j : CoordinateIndex W,ZMod (prime W j)
abbrev CoordinateQuery := Finset (CoordinateIndex W) → CoordinateValues W → Bool
abbrev CoordinateAlphabets := ∀ j : CoordinateIndex W,List (ZMod (prime W j))

structure LearnedProjectionEquation where
  support : Finset (CoordinateIndex W)
  target : CoordinateIndex W
  equation : AnchoredEquation (ZMod (prime W target))
    (Fintype.card (matchingPrefix W support target)+1)

noncomputable def LearnedProjectionEquation.Holds (e : LearnedProjectionEquation W)
    (t : CoordinateValues W) : Prop := by
  letI : Fact (prime W e.target).Prime := ⟨prime_isPrime W e.target⟩
  exact e.equation.Holds (fullProjectionVector W e.support e.target
    (fun j => t j.val) (t e.target))

structure IndependentPrefixState where
  processed : Finset (CoordinateIndex W)
  independent : Finset (CoordinateIndex W)
  equations : List (LearnedProjectionEquation W)

noncomputable def IndependentPrefixState.Holds (s : IndependentPrefixState W)
    (t : CoordinateValues W) : Prop := ∀ e∈s.equations,e.Holds W t

noncomputable def zeroFiberFull (query : CoordinateQuery W) (alphabet : CoordinateAlphabets W)
    (S : Finset (CoordinateIndex W)) (last : CoordinateIndex W) : Bool :=
  (alphabet last).all (fun z => query (insert last S) (projectionQuery W S last 0 z))

noncomputable def advanceIndependentPrefix (query : CoordinateQuery W) (alphabet : CoordinateAlphabets W)
    (last : CoordinateIndex W) (s : IndependentPrefixState W) : IndependentPrefixState W := by
  classical
  exact if last∈s.processed then s else
    if zeroFiberFull W query alphabet s.independent last then
      ⟨insert last s.processed,insert last s.independent,s.equations⟩ else
      ⟨insert last s.processed,s.independent,
        ⟨s.independent,last,(learnFullProjection W s.independent last query (alphabet last)).1⟩::s.equations⟩

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    (q : ∀ x,OperationHom (B.operation x) (v x))

def HasCoordinateProjection (S : Finset (CoordinateIndex W)) (t : CoordinateValues W) : Prop :=
  ∃ a∈P.Solutions,∀ j∈S,solutionCoordinates B W q a j=t j

def PrefixIndependent (S : Finset (CoordinateIndex W)) : Prop :=
  ∀ u : PrefixValues W S,∃ a∈P.Solutions,∀ j : S,solutionCoordinates B W q a j.val=u j

def CoordinatesDetermine (S T : Finset (CoordinateIndex W)) : Prop :=
  ∀ a∈P.Solutions,∀ b∈P.Solutions,
    (∀ j∈S,solutionCoordinates B W q a j=solutionCoordinates B W q b j) →
      ∀ j∈T,solutionCoordinates B W q a j=solutionCoordinates B W q b j

structure IndependentPrefixInvariant (s : IndependentPrefixState W) : Prop where
  subset : s.independent⊆s.processed
  independent : PrefixIndependent W B P q s.independent
  determines : CoordinatesDetermine W B P q s.independent s.processed
  exact : ∀ t,s.Holds W t ↔ HasCoordinateProjection W B P q s.processed t

omit [Fintype D] [DecidableEq D] in
theorem projection_insert_iff
    {S T : Finset (CoordinateIndex W)} (hST : S⊆T)
    (hdet : CoordinatesDetermine W B P q S T) (last : CoordinateIndex W) (t : CoordinateValues W) :
    HasCoordinateProjection W B P q (insert last T) t ↔
      HasCoordinateProjection W B P q T t ∧
        ((fun j : S => t j.val),t last)∈solutionProjection B P W q S last := by
  classical
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨⟨a,ha,fun j hj => h j (Finset.mem_insert_of_mem hj)⟩,
      a,ha,fun j => h j.val (Finset.mem_insert_of_mem (hST j.property)),
        h last (Finset.mem_insert_self _ _)⟩
  · rintro ⟨⟨b,hb,hbold⟩,a,ha,hprefix,hlast⟩
    have hold := hdet a ha b hb (fun j hj =>
      (hprefix ⟨j,hj⟩).trans (hbold j (hST hj)).symm)
    refine ⟨a,ha,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with he|hj
    · subst j; exact hlast
    · exact (hold j hj).trans (hbold j hj)

omit [Fintype D] [DecidableEq D] in
theorem independent_insert_of_full {S : Finset (CoordinateIndex W)} (last : CoordinateIndex W)
    (hfull : solutionProjection B P W q S last=Set.univ) :
    PrefixIndependent W B P q (insert last S) := by
  classical
  intro u
  have hmem : ((fun j : S => u ⟨j.val,Finset.mem_insert_of_mem j.property⟩),
      u ⟨last,Finset.mem_insert_self _ _⟩)∈solutionProjection B P W q S last := by rw [hfull]; trivial
  obtain ⟨a,ha,hprefix,hlast⟩ := hmem
  refine ⟨a,ha,?_⟩
  rintro ⟨j,hj⟩
  rcases Finset.mem_insert.mp hj with he|hj
  · subst j; exact hlast
  · exact hprefix ⟨j,hj⟩

variable (query : CoordinateQuery W)
    (hquery : ∀ T t,query T t=true ↔ HasCoordinateProjection W B P q T t)
    (alphabet : CoordinateAlphabets W) (complete : ∀ j z,z∈alphabet j)

include hquery complete in
omit [Fintype D] [DecidableEq D] in
theorem zeroFiberFull_iff {S : Finset (CoordinateIndex W)} {last : CoordinateIndex W}
    (hnew : last∉S) (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)
    (hind : PrefixIndependent W B P q S) :
    zeroFiberFull W query alphabet S last=true ↔ solutionProjection B P W q S last=Set.univ := by
  classical
  letI : Fact (prime W last).Prime := ⟨prime_isPrime W last⟩
  have hcheck (z) : query (insert last S) (projectionQuery W S last 0 z)=true ↔
      (0,z)∈solutionProjection B P W q S last :=
    (hquery _ _).trans (selected_query_iff_projection B P W q S last hnew 0 z)
  constructor
  · intro htest
    have hall : ∀ z,(0,z)∈solutionProjection B P W q S last :=
      fun z => (hcheck z).mp ((List.all_eq_true.mp htest) z (complete last z))
    rcases solutionProjection_full_or_affine_graph B P W q S last hP hr hind with hfull|⟨f,b,hgraph⟩
    · exact hfull
    · exact False.elim (zero_ne_one (((hgraph 0 0).mp (hall 0)).trans ((hgraph 0 1).mp (hall 1)).symm))
  · intro hfull
    apply List.all_eq_true.mpr
    intro z _
    exact (hcheck z).mpr (by rw [hfull]; trivial)

omit [Fintype D] [DecidableEq D] in
theorem new_coordinate_determined_of_not_full {S : Finset (CoordinateIndex W)}
    (last : CoordinateIndex W) (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)
    (hind : PrefixIndependent W B P q S)
    (hproper : solutionProjection B P W q S last≠Set.univ) :
    CoordinatesDetermine W B P q S {last} := by
  rcases solutionProjection_full_or_affine_graph B P W q S last hP hr hind with hfull|⟨f,b,hgraph⟩
  · exact False.elim (hproper hfull)
  · intro a ha a' ha' hsame j hj
    have hjlast : j=last := Finset.mem_singleton.mp hj
    subst j
    have hprefix : (fun j : S => solutionCoordinates B W q a j.val)=
        (fun j : S => solutionCoordinates B W q a' j.val) := funext (fun j => hsame j.val j.property)
    have hleft := (hgraph _ _).mp ⟨a,ha,fun _ => rfl,rfl⟩
    have hright := (hgraph _ _).mp ⟨a',ha',fun _ => rfl,rfl⟩
    change solutionCoordinates B W q a last=
      f (fun j : S => solutionCoordinates B W q a j.val)+b at hleft
    change solutionCoordinates B W q a' last=
      f (fun j : S => solutionCoordinates B W q a' j.val)+b at hright
    rw [hprefix] at hleft
    exact hleft.trans hright.symm

end ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins
