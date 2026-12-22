import ImpDichotomy.CSP.NativeParallelogramDomains

/-!
# The literal surrounding system used in source 9.9

Original internal names are retained only in the old body. The replacement
uses the original free names, fresh auxiliary free names and three fresh
internal copies. Every clause is an actual renaming of an original body
or background clause. Thus the surrounding system is a concrete expanded
cover of the original whole system with a surjective parent map.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra Relations

variable {X : Type} {A : X → Type} {m l k : ℕ} [DecidableEq X]

abbrev MixedVariable (free : Finset X) := X ⊕ (free ⊕ (Fin 3 × Internal free))

def mixedParent (free : Finset X) : MixedVariable free → X
  | .inl x => x
  | .inr (.inl x) => x.val
  | .inr (.inr x) => x.2.val

def replacementEmbedding (free : Finset X) : Variable free → MixedVariable free
  | .inl x => .inl x.val
  | .inr z => .inr z

@[simp] theorem mixedParent_embedding (free : Finset X) (z : Variable free) :
    mixedParent free (replacementEmbedding free z)=parent free z := by
  rcases z with x | (x | ⟨r,x⟩) <;> rfl

theorem replacementEmbedding_injective (free : Finset X) :
    Function.Injective (replacementEmbedding free) := by
  intro z z' h
  rcases z with x | z <;> rcases z' with x' | z'
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
  · exact (Sum.noConfusion h)
  · exact (Sum.noConfusion h)
  · exact congrArg Sum.inr (Sum.inr.inj h)

theorem mixedParent_surjective (free : Finset X) : Function.Surjective (mixedParent free) :=
  fun x => ⟨.inl x,rfl⟩

def mixedCopyName (free : Finset X) (S : Set free) [DecidablePred (fun i => i∈S)]
    (r : Fin 3) (x : X) : MixedVariable free := replacementEmbedding free (copyName free S r x)

theorem mixedParent_copyName (free : Finset X) (S : Set free) [DecidablePred (fun i => i∈S)]
    (r : Fin 3) (x : X) : mixedParent free (mixedCopyName free S r x)=x :=
  (mixedParent_embedding free _).trans (parent_copyName free S r x)

def originalConstraints (U : System X A m) (free : Finset X) :
    List (Constraint (MixedVariable free) (fun y => A (mixedParent free y))) :=
  List.ofFn (fun j => (U.constraint j).renameVariables (mixedParent free) Sum.inl (fun _ => rfl))

def mixedBodyConstraints (U : System X A m) (free : Finset X) (S : Set free)
    [DecidablePred (fun i => i∈S)] (r : Fin 3) :
    List (Constraint (MixedVariable free) (fun y => A (mixedParent free y))) :=
  List.ofFn (fun j => (U.constraint j).renameVariables (mixedParent free)
    (mixedCopyName free S r) (mixedParent_copyName free S r))

def mixedBackgroundConstraints (V : System X A l) (free : Finset X) :
    List (Constraint (MixedVariable free) (fun y => A (mixedParent free y))) :=
  List.ofFn (fun j => (V.constraint j).renameVariables (mixedParent free) Sum.inl (fun _ => rfl))

def mixedConstraints (U : System X A m) (V : System X A l) (free : Finset X)
    (S : Set free) [DecidablePred (fun i => i∈S)] :
    List (Constraint (MixedVariable free) (fun y => A (mixedParent free y))) :=
  originalConstraints U free ++
    (List.ofFn (mixedBodyConstraints U free S)).flatten ++ mixedBackgroundConstraints V free

def mixedSystem (U : System X A m) (V : System X A l) (free : Finset X)
    (S : Set free) [DecidablePred (fun i => i∈S)] := ConstraintList.system (mixedConstraints U V free S)

theorem mixedConstraints_length (U : System X A m) (V : System X A l) (free : Finset X)
    (S : Set free) [DecidablePred (fun i => i∈S)] :
    (mixedConstraints U V free S).length=4*m+l := by
  simp [mixedConstraints,originalConstraints,mixedBodyConstraints,mixedBackgroundConstraints]
  omega

def originalRead (free : Finset X) (a : ∀ y,A (mixedParent free y)) : ∀ x,A x :=
  fun x => a (.inl x)

def replacementRead (free : Finset X) (a : ∀ y,A (mixedParent free y)) : ∀ z,A (parent free z)
  | .inl x => a (.inl x.val)
  | .inr (.inl x) => a (.inr (.inl x))
  | .inr (.inr x) => a (.inr (.inr x))

theorem mixed_compatible (U : System X A m) (V : System X A l) (free : Finset X)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (w : ∀ x,(Fin k → A x) → A x) (hU : U.PreservedBy w) (hV : V.PreservedBy w) :
    (mixedSystem U V free S).PreservedBy (fun y => w (mixedParent free y)) := by
  change ∀ j,((ConstraintList.system (mixedConstraints U V free S)).constraint j).Compatible
    (fun y => w (mixedParent free y))
  apply ConstraintList.compatible
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      exact (U.constraint j).renamed_compatible _ _ _ w (hU j)
    · obtain ⟨cs,hcs,hc⟩ := List.mem_flatten.mp hc
      obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hcs
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      exact (U.constraint j).renamed_compatible _ _ _ w (hU j)
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    exact (V.constraint j).renamed_compatible _ _ _ w (hV j)

private theorem renamed_covered (U : System X A m) (V : System X A l)
    (free : Finset X) (c : Constraint X A) (j : Fin (m+l))
    (hj : (whole U V).constraint j=c) (hinj : Function.Injective c.scope)
    (rename : X → MixedVariable free) (hparent : ∀ x,mixedParent free (rename x)=x) :
    let d := c.renameVariables (mixedParent free) rename hparent
    Function.Injective (d.pushForward (mixedParent free)).scope ∧
      ∃ q,(d.pushForward (mixedParent free)).WeakerOrEquivalent ((whole U V).constraint q) := by
  refine ⟨?_,j,?_⟩
  · rw [Constraint.renamed_parent_scope_eq]
    exact hinj
  · rw [hj]
    exact c.renamed_parent_weakerEquivalent _ _ _

theorem mixed_covering (U : System X A m) (V : System X A l) (free : Finset X)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope) :
    ExpandedCovering (whole U V) (mixedParent free) (mixedSystem U V free S) := by
  have all (c : Constraint (MixedVariable free) (fun y => A (mixedParent free y)))
      (hc : c∈mixedConstraints U V free S) :
      Function.Injective (c.pushForward (mixedParent free)).scope ∧
        ∃ q,(c.pushForward (mixedParent free)).WeakerOrEquivalent ((whole U V).constraint q) := by
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
        exact renamed_covered U V free (U.constraint j) (j.castAdd l)
          (Fin.addCases_left (motive := fun _ : Fin (m+l) => Constraint X A)
            (left := U.constraint) (right := V.constraint) j) (hinjU j) Sum.inl (fun _ => rfl)
      · obtain ⟨cs,hcs,hc⟩ := List.mem_flatten.mp hc
        obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hcs
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
        exact renamed_covered U V free (U.constraint j) (j.castAdd l)
          (Fin.addCases_left (motive := fun _ : Fin (m+l) => Constraint X A)
            (left := U.constraint) (right := V.constraint) j) (hinjU j)
          (mixedCopyName free S r) (mixedParent_copyName free S r)
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      exact renamed_covered U V free (V.constraint j) (j.natAdd m)
        (Fin.addCases_right (motive := fun _ : Fin (m+l) => Constraint X A)
          (left := U.constraint) (right := V.constraint) j) (hinjV j) Sum.inl (fun _ => rfl)
  exact ⟨fun t => Or.inl (all _ (List.get_mem (mixedConstraints U V free S) t))⟩

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
