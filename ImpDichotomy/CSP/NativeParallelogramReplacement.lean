import ImpDichotomy.CSP.ParallelogramCopies
import ImpDichotomy.CSP.LinearKeyInstanceBridges
import ImpDichotomy.CSP.ConstraintListSystems
import ImpDichotomy.CSP.HeterogeneousRenaming

/-!
# The literal native three-copy replacement of a subformula

The original formula is a body followed by a background whose scopes are
free names.  The replacement has two free-name copies and three disjoint
copies of every internal name.  Its constraint list consists of exactly
three renamed body lists followed by one renamed background list.  In
particular, old internal names are not silently retained as extra names.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Relations

variable {X : Type} {A : X → Type} {m l k : ℕ} [DecidableEq X]

def whole (U : System X A m) (V : System X A l) : System X A (m+l) :=
  ⟨Fin.addCases U.constraint V.constraint⟩

omit [DecidableEq X] in
theorem whole_solutions_iff (U : System X A m) (V : System X A l) (a : ∀ x, A x) :
    a ∈ (whole U V).Solutions ↔ a ∈ U.Solutions ∧ a ∈ V.Solutions := by
  constructor
  · intro h
    exact ⟨fun j => by simpa [whole] using h (j.castAdd l),
      fun j => by simpa [whole] using h (j.natAdd m)⟩
  · rintro ⟨hU,hV⟩ j
    refine Fin.addCases (fun q => ?_) (fun q => ?_) j
    · simpa [whole] using hU q
    · simpa [whole] using hV q

abbrev Internal (free : Finset X) := {x : X // x ∉ free}
abbrev Variable (free : Finset X) := free ⊕ (free ⊕ (Fin 3 × Internal free))

def parent (free : Finset X) : Variable free → X
  | .inl x => x.val
  | .inr (.inl x) => x.val
  | .inr (.inr x) => x.2.val

def pattern (free : Finset X) (S : Set free) [DecidablePred (fun i => i ∈ S)]
    (r : Fin 3) (i : free) : Variable free :=
  if r = 0 then (if i ∈ S then .inl i else .inr (.inl i))
  else if r = 1 then (if i ∈ S then .inr (.inl i) else .inl i)
  else .inr (.inl i)

omit [DecidableEq X] in
theorem parent_pattern (free : Finset X) (S : Set free) [DecidablePred (fun i => i ∈ S)]
    (r : Fin 3) (i : free) : parent free (pattern free S r i) = i.val := by
  unfold pattern
  split_ifs <;> rfl

def copyName (free : Finset X) (S : Set free) [DecidablePred (fun i => i ∈ S)]
    (r : Fin 3) (x : X) : Variable free :=
  if hx : x ∈ free then pattern free S r ⟨x,hx⟩ else .inr (.inr (r,⟨x,hx⟩))

theorem parent_copyName (free : Finset X) (S : Set free) [DecidablePred (fun i => i ∈ S)]
    (r : Fin 3) (x : X) : parent free (copyName free S r x) = x := by
  unfold copyName
  split_ifs with hx
  · exact parent_pattern free S r ⟨x,hx⟩
  · rfl

/-- Outside the background's actual scope this map chooses the first
internal copy; those values are irrelevant to every background clause. -/
def backgroundName (free : Finset X) (x : X) : Variable free :=
  if hx : x ∈ free then .inl ⟨x,hx⟩ else .inr (.inr (0,⟨x,hx⟩))

theorem parent_backgroundName (free : Finset X) (x : X) :
    parent free (backgroundName free x) = x := by
  unfold backgroundName
  split_ifs <;> rfl

def bodyConstraints (U : System X A m) (free : Finset X) (S : Set free)
    [DecidablePred (fun i => i ∈ S)] (r : Fin 3) :
    List (Constraint (Variable free) (fun z => A (parent free z))) :=
  List.ofFn (fun j => (U.constraint j).renameVariables (parent free)
    (copyName free S r) (parent_copyName free S r))

def backgroundConstraints (V : System X A l) (free : Finset X) :
    List (Constraint (Variable free) (fun z => A (parent free z))) :=
  List.ofFn (fun j => (V.constraint j).renameVariables (parent free)
    (backgroundName free) (parent_backgroundName free))

def constraints (U : System X A m) (V : System X A l) (free : Finset X) (S : Set free)
    [DecidablePred (fun i => i ∈ S)] :
    List (Constraint (Variable free) (fun z => A (parent free z))) :=
  (List.ofFn (bodyConstraints U free S)).flatten ++ backgroundConstraints V free

def replacement (U : System X A m) (V : System X A l) (free : Finset X) (S : Set free)
    [DecidablePred (fun i => i ∈ S)] := ConstraintList.system (constraints U V free S)

theorem constraints_length (U : System X A m) (V : System X A l) (free : Finset X)
    (S : Set free) [DecidablePred (fun i => i ∈ S)] :
    (constraints U V free S).length = 3*m+l := by
  simp [constraints,bodyConstraints,backgroundConstraints]
  omega

def rowRead (free : Finset X) (S : Set free) [DecidablePred (fun i => i ∈ S)]
    (r : Fin 3) (a : ∀ z, A (parent free z)) : ∀ x, A x :=
  Constraint.renameAssignment (parent free) (copyName free S r) (parent_copyName free S r) a

def backgroundRead (free : Finset X) (a : ∀ z, A (parent free z)) : ∀ x, A x :=
  Constraint.renameAssignment (parent free) (backgroundName free) (parent_backgroundName free) a

theorem solutions_iff (U : System X A m) (V : System X A l) (free : Finset X)
    (S : Set free) [DecidablePred (fun i => i ∈ S)] (a : ∀ z, A (parent free z)) :
    a ∈ (replacement U V free S).Solutions ↔
      (∀ r : Fin 3, rowRead free S r a ∈ U.Solutions) ∧ backgroundRead free a ∈ V.Solutions := by
  unfold replacement
  rw [ConstraintList.solutions_iff]
  simp only [constraints,List.mem_append,List.mem_flatten,List.mem_ofFn]
  constructor
  · intro h
    constructor
    · intro r j
      exact h _ (Or.inl ⟨bodyConstraints U free S r,⟨r,rfl⟩,
        List.mem_ofFn.mpr ⟨j,rfl⟩⟩)
    · intro j
      exact h _ (Or.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))
  · rintro ⟨hU,hV⟩ c (⟨cs,⟨r,rfl⟩,hc⟩ | hc)
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      exact hU r j
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      exact hV j

theorem compatible (U : System X A m) (V : System X A l) (free : Finset X)
    (S : Set free) [DecidablePred (fun i => i ∈ S)]
    (w : ∀ x, (Fin k → A x) → A x) (hU : U.PreservedBy w) (hV : V.PreservedBy w) :
    (replacement U V free S).PreservedBy (fun z => w (parent free z)) := by
  change ∀ j, ((ConstraintList.system (constraints U V free S)).constraint j).Compatible
    (fun z => w (parent free z))
  apply ConstraintList.compatible
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨cs,hcs,hc⟩ := List.mem_flatten.mp hc
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hcs
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    exact (U.constraint j).renamed_compatible _ _ _ w (hU j)
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    exact (V.constraint j).renamed_compatible _ _ _ w (hV j)

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
