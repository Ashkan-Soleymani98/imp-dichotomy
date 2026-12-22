import ImpDichotomy.CSP.NativeParallelogramReplacement

/-! # Exact boundary semantics of the native three-copy replacement -/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Relations

variable {X : Type} {A : X → Type} {m l : ℕ} [DecidableEq X]

def boundaryRelation (U : System X A m) (free : Finset X) : Set (∀ i : free, A i.val) :=
  {a | ∃ u ∈ U.Solutions, ∀ i : free, u i.val = a i}

def corner (free : Finset X) (S : Set free) [DecidablePred (fun i => i ∈ S)]
    (a b : ∀ i : free, A i.val) (r : Fin 3) : ∀ i : free, A i.val :=
  if r = 0 then splice S a b else if r = 1 then splice S b a else b

def assemble (free : Finset X) (a b : ∀ i : free, A i.val) (rows : Fin 3 → ∀ x, A x) :
    ∀ z : Variable free, A (parent free z)
  | .inl i => a i
  | .inr (.inl i) => b i
  | .inr (.inr p) => rows p.1 p.2.val

omit [DecidableEq X] in
private theorem renameRead_of_eq {Y : Type} (p : Y → X) (f : X → Y)
    (hf : ∀ x, p (f x) = x) (t : ∀ z, A (p z)) {x : X} {z : Y}
    (h : f x = z) (e : p z = x) :
    Constraint.renameAssignment p f hf t x = castValue e (t z) := by
  subst z
  rfl

theorem backgroundRead_assemble (free : Finset X) (a b : ∀ i : free, A i.val)
    (rows : Fin 3 → ∀ x, A x) (i : free) :
    backgroundRead free (assemble free a b rows) i.val = a i := by
  exact renameRead_of_eq (parent free) (backgroundName free) (parent_backgroundName free)
    (assemble free a b rows) (x := i.val) (z := .inl i) (by simp [backgroundName]) rfl

def firstBoundary (free : Finset X) (t : ∀ z : Variable free, A (parent free z)) :
    ∀ i : free, A i.val := fun i => t (.inl i)

def secondBoundary (free : Finset X) (t : ∀ z : Variable free, A (parent free z)) :
    ∀ i : free, A i.val := fun i => t (.inr (.inl i))

theorem rowRead_free (free : Finset X) (S : Set free) [DecidablePred (fun i => i ∈ S)]
    (t : ∀ z : Variable free, A (parent free z)) (r : Fin 3) (i : free) :
    rowRead free S r t i.val = corner free S (firstBoundary free t) (secondBoundary free t) r i := by
  fin_cases r <;> by_cases hi : i ∈ S
  all_goals
    simp [corner,splice,hi,firstBoundary,secondBoundary]
    first
    | refine renameRead_of_eq (parent free) _ (parent_copyName free S _) t (z := .inl i) ?_ rfl
    | refine renameRead_of_eq (parent free) _ (parent_copyName free S _) t (z := .inr (.inl i)) ?_ rfl
    simp [copyName,pattern,parent,hi]

theorem backgroundRead_free (free : Finset X) (t : ∀ z : Variable free, A (parent free z))
    (i : free) : backgroundRead free t i.val = firstBoundary free t i := by
  exact renameRead_of_eq (parent free) (backgroundName free) (parent_backgroundName free)
    t (x := i.val) (z := .inl i) (by simp [backgroundName]) rfl

theorem rowRead_assemble (free : Finset X) (S : Set free) [DecidablePred (fun i => i ∈ S)]
    (a b : ∀ i : free, A i.val) (rows : Fin 3 → ∀ x, A x)
    (hrows : ∀ r i, rows r i.val = corner free S a b r i) (r : Fin 3) :
    rowRead free S r (assemble free a b rows) = rows r := by
  funext x
  by_cases hx : x ∈ free
  · exact (rowRead_free free S (assemble free a b rows) r ⟨x,hx⟩).trans (hrows r ⟨x,hx⟩).symm
  · exact renameRead_of_eq (parent free) (copyName free S r) (parent_copyName free S r)
      (assemble free a b rows) (x := x) (z := .inr (.inr (r,⟨x,hx⟩))) (by simp [copyName,hx]) rfl

/-- The actual fresh variable system realizes precisely the displayed
three-corner extension conjoined with the unchanged background. -/
theorem satisfiable_iff (U : System X A m) (V : System X A l) (free : Finset X)
    (hV : ∀ j i, (V.constraint j).scope i ∈ free)
    (S : Set free) [DecidablePred (fun i => i ∈ S)] :
    (replacement U V free S).Solutions.Nonempty ↔
      (boundaryRelation V free ∩ parallelogramExtension (boundaryRelation U free) S).Nonempty := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨hU,hB⟩ := (solutions_iff U V free S t).mp ht
    refine ⟨firstBoundary free t, ⟨backgroundRead free t,hB,backgroundRead_free free t⟩,
      secondBoundary free t, ?_, ?_, ?_⟩
    · refine ⟨rowRead free S 0 t,hU 0,?_⟩
      intro i
      exact rowRead_free free S t 0 i
    · refine ⟨rowRead free S 1 t,hU 1,?_⟩
      intro i
      exact rowRead_free free S t 1 i
    · refine ⟨rowRead free S 2 t,hU 2,?_⟩
      intro i
      exact rowRead_free free S t 2 i
  · rintro ⟨a,⟨v,hv,hva⟩,b,hab,hba,hb⟩
    have hwitness : ∀ r : Fin 3, ∃ u ∈ U.Solutions, ∀ i, u i.val = corner free S a b r i := by
      intro r
      fin_cases r
      · exact hab
      · exact hba
      · exact hb
    choose rows hrows hfree using hwitness
    refine ⟨assemble free a b rows,(solutions_iff U V free S _).mpr ⟨?_,?_⟩⟩
    · intro r
      rw [rowRead_assemble free S a b rows hfree r]
      exact hrows r
    · intro j
      have heq : (fun i => backgroundRead free (assemble free a b rows) ((V.constraint j).scope i)) =
          (fun i => v ((V.constraint j).scope i)) := by
        funext i
        exact (backgroundRead_assemble free a b rows ⟨_,hV j i⟩).trans (hva ⟨_,hV j i⟩).symm
      change (fun i => backgroundRead free (assemble free a b rows) ((V.constraint j).scope i)) ∈
        (V.constraint j).relation
      rw [heq]
      exact hv j

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
