import ImpDichotomy.CSP.NativeParallelogramSemantics

/-!
# Literal final-domain semantics and the concrete source 9.9 obligation

`ThreeCopyUnsat` names only the actual constructed replacement systems.
It is a local induction obligation, not a proved solver or an axiom.
The semantic equivalence below permits source 9.5 to consume exactly
these smaller-final-instance induction conclusions.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Relations

variable {X : Type} {A : X → Type} {m l : ℕ} [Fintype X] [DecidableEq X]
  [∀ x, Finite (A x)]

omit [Fintype X] [DecidableEq X] [∀ x, Finite (A x)] in
theorem reducedBoundary_iff (U : System X A m) (D : ∀ x, Set (A x)) (free : Finset X)
    (a : ∀ i : free, D i.val) :
    a ∈ LinearTags.reducedBoundary U D free ↔
      ∃ u ∈ U.restrictedSolutions D, ∀ i : free, u i.val = (a i).val := by
  constructor
  · rintro ⟨u,hu,heq⟩
    exact ⟨u,hu,fun i => congrFun heq i⟩
  · rintro ⟨u,hu,heq⟩
    exact ⟨u,hu,funext heq⟩

omit [Fintype X] [DecidableEq X] [∀ x, Finite (A x)] in
private theorem castValue_mem {x y : X} (D : ∀ x, Set (A x)) (e : x=y)
    (a : A x) (ha : a ∈ D x) : castValue e a ∈ D y := by
  cases e
  exact ha

omit [Fintype X] [∀ x, Finite (A x)] in
theorem rowRead_domains (D : ∀ x, Set (A x)) (free : Finset X) (S : Set free)
    [DecidablePred (fun i => i ∈ S)] (t : ∀ z, A (parent free z))
    (ht : ∀ z, t z ∈ D (parent free z)) (r : Fin 3) :
    ∀ x, rowRead free S r t x ∈ D x := by
  intro x
  exact castValue_mem D (parent_copyName free S r x) _ (ht _)

omit [Fintype X] [∀ x, Finite (A x)] in
theorem backgroundRead_domains (D : ∀ x, Set (A x)) (free : Finset X)
    (t : ∀ z, A (parent free z)) (ht : ∀ z, t z ∈ D (parent free z)) :
    ∀ x, backgroundRead free t x ∈ D x := by
  intro x
  exact castValue_mem D (parent_backgroundName free x) _ (ht _)

omit [Fintype X] [DecidableEq X] [∀ x, Finite (A x)] in
theorem assemble_domains (D : ∀ x, Set (A x)) (free : Finset X)
    (a b : ∀ i : free, D i.val) (rows : Fin 3 → ∀ x, A x)
    (hrows : ∀ r x, rows r x ∈ D x) :
    ∀ z, assemble free (domainValues a) (domainValues b) rows z ∈ D (parent free z) := by
  intro z
  rcases z with i | (i | ⟨r,x⟩)
  · exact (a i).property
  · exact (b i).property
  · exact hrows r x.val

omit [Fintype X] [DecidableEq X] [∀ x, Finite (A x)] in
theorem corner_values (D : ∀ x, Set (A x)) (free : Finset X) (S : Set free)
    [DecidablePred (fun i => i ∈ S)] (a b : ∀ i : free, D i.val) (r : Fin 3) :
    domainValues (corner (A := fun x => D x) free S a b r) =
      corner free S (domainValues a) (domainValues b) r := by
  funext i
  unfold corner
  split_ifs <;> by_cases hi : i ∈ S <;> simp [domainValues,splice,hi]

omit [Fintype X] [∀ x, Finite (A x)] in
theorem restricted_satisfiable_iff (U : System X A m) (V : System X A l)
    (D : ∀ x, Set (A x)) (free : Finset X)
    (hV : ∀ j i, (V.constraint j).scope i ∈ free)
    (S : Set free) [DecidablePred (fun i => i ∈ S)] :
    ((replacement U V free S).restrictedSolutions (fun z => D (parent free z))).Nonempty ↔
      (LinearTags.reducedBoundary V D free ∩
        parallelogramExtension (LinearTags.reducedBoundary U D free) S).Nonempty := by
  constructor
  · rintro ⟨t,htsol,htdom⟩
    obtain ⟨hU,hB⟩ := (solutions_iff U V free S t).mp htsol
    let a : ∀ i : free, D i.val := fun i => ⟨t (.inl i),htdom (.inl i)⟩
    let b : ∀ i : free, D i.val := fun i => ⟨t (.inr (.inl i)),htdom (.inr (.inl i))⟩
    have hr (r : Fin 3) : corner (A := fun x => D x) free S a b r ∈
        LinearTags.reducedBoundary U D free := by
      apply (reducedBoundary_iff U D free _).mpr
      refine ⟨rowRead free S r t,⟨hU r,rowRead_domains D free S t htdom r⟩,?_⟩
      intro i
      exact (rowRead_free free S t r i).trans (congrFun (corner_values D free S a b r) i).symm
    refine ⟨a,(reducedBoundary_iff V D free a).mpr
      ⟨backgroundRead free t,⟨hB,backgroundRead_domains D free t htdom⟩,backgroundRead_free free t⟩,
      b,hr 0,hr 1,hr 2⟩
  · rintro ⟨a,ha,b,hab,hba,hb⟩
    obtain ⟨v,hv,hva⟩ := (reducedBoundary_iff V D free a).mp ha
    have hwitness : ∀ r : Fin 3, ∃ u ∈ U.restrictedSolutions D,
        ∀ i : free, u i.val = corner free S (domainValues a) (domainValues b) r i := by
      intro r
      have hcorner : corner (A := fun x => D x) free S a b r ∈
          LinearTags.reducedBoundary U D free := by
        fin_cases r
        · exact hab
        · exact hba
        · exact hb
      obtain ⟨u,hu,hufree⟩ := (reducedBoundary_iff U D free _).mp hcorner
      exact ⟨u,hu,fun i => (hufree i).trans (congrFun (corner_values D free S a b r) i)⟩
    choose rows hrows hfree using hwitness
    refine ⟨assemble free (domainValues a) (domainValues b) rows,?_,
      assemble_domains D free a b rows (fun r => (hrows r).2)⟩
    apply (solutions_iff U V free S _).mpr
    constructor
    · intro r
      rw [rowRead_assemble free S _ _ rows hfree r]
      exact (hrows r).1
    · intro j
      have heq : (fun i => backgroundRead free
          (assemble free (domainValues a) (domainValues b) rows) ((V.constraint j).scope i)) =
          (fun i => v ((V.constraint j).scope i)) := by
        funext i
        exact (backgroundRead_assemble free _ _ rows ⟨_,hV j i⟩).trans (hva ⟨_,hV j i⟩).symm
      change (fun i => backgroundRead free
        (assemble free (domainValues a) (domainValues b) rows) ((V.constraint j).scope i)) ∈
          (V.constraint j).relation
      rw [heq]
      exact hv.1 j

/-- The exact local conclusion requested from smaller-final 9.9 IH. -/
def ThreeCopyUnsat (U : System X A m) (V : System X A l)
    (D : ∀ x, Set (A x)) (free : Finset X) : Prop :=
  ∀ (S : Set free) [DecidablePred (fun i => i ∈ S)],
    (replacement U V free S).restrictedSolutions (fun z => D (parent free z)) = ∅

omit [Fintype X] [∀ x, Finite (A x)] in
theorem threeCopyUnsat_iff (U : System X A m) (V : System X A l)
    (D : ∀ x, Set (A x)) (free : Finset X)
    (hV : ∀ j i, (V.constraint j).scope i ∈ free) :
    ThreeCopyUnsat U V D free ↔
      ∀ (S : Set free) [DecidablePred (fun i => i ∈ S)],
        Disjoint (LinearTags.reducedBoundary V D free)
          (parallelogramExtension (LinearTags.reducedBoundary U D free) S) := by
  constructor
  · intro h S _
    rw [Set.disjoint_iff_inter_eq_empty]
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    have hnew := (restricted_satisfiable_iff U V D free hV S).mpr hne
    rw [h S] at hnew
    exact Set.not_nonempty_empty hnew
  · intro h S _
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    have hold := (restricted_satisfiable_iff U V D free hV S).mp hne
    rw [Set.disjoint_iff_inter_eq_empty.mp (h S)] at hold
    exact Set.not_nonempty_empty hold

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
