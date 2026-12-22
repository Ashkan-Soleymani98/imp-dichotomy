import ImpDichotomy.CSP.NativeParallelogramMixedSemantics

/-!
# Arbitrary current domains and terminal merging for source 9.9

Domain families may differ between original internal names and their
fresh copies. The exact restriction semantics therefore uses two actual
projected families, rather than a single parent-pulled family. At singleton
shared boundary domains, a body solution and a replacement solution give
an original whole solution.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Relations

variable {X : Type} {A : X → Type} {m l : ℕ} [DecidableEq X]

def originalDomains (free : Finset X) (E : ∀ y,Set (A (mixedParent free y))) (x : X) : Set (A x) :=
  E (.inl x)

def replacementDomains (free : Finset X) (E : ∀ y,Set (A (mixedParent free y))) : ∀ z,Set (A (parent free z))
  | .inl x => E (.inl x.val)
  | .inr (.inl x) => E (.inr (.inl x))
  | .inr (.inr x) => E (.inr (.inr x))

def assembleDomains (free : Finset X) (B : ∀ x,Set (A x))
    (C : ∀ z,Set (A (parent free z))) : ∀ y,Set (A (mixedParent free y))
  | .inl x => B x
  | .inr (.inl x) => C (.inr (.inl x))
  | .inr (.inr x) => C (.inr (.inr x))

theorem originalDomains_assemble (free : Finset X) (B : ∀ x,Set (A x))
    (C : ∀ z,Set (A (parent free z))) : originalDomains free (assembleDomains free B C)=B := rfl

theorem replacementDomains_assemble (free : Finset X) (B : ∀ x,Set (A x))
    (C : ∀ z,Set (A (parent free z))) (hfree : ∀ x : free,B x.val=C (.inl x)) :
    replacementDomains free (assembleDomains free B C)=C := by
  funext z
  rcases z with x | (x | ⟨r,x⟩)
  · exact hfree x
  · rfl
  · rfl

theorem mixed_domains_iff (free : Finset X) (E : ∀ y,Set (A (mixedParent free y)))
    (a : ∀ y,A (mixedParent free y)) :
    (∀ y,a y∈E y) ↔
      (∀ x,originalRead free a x∈originalDomains free E x) ∧
        ∀ z,replacementRead free a z∈replacementDomains free E z := by
  constructor
  · intro h
    refine ⟨fun x => h (.inl x),?_⟩
    intro z
    rcases z with x | (x | ⟨r,x⟩)
    · exact h (.inl x.val)
    · exact h (.inr (.inl x))
    · exact h (.inr (.inr (r,x)))
  · rintro ⟨hU,hR⟩ y
    rcases y with x | (x | ⟨r,x⟩)
    · exact hU x
    · exact hR (.inr (.inl x))
    · exact hR (.inr (.inr (r,x)))

theorem mixed_restricted_solutions_iff (U : System X A m) (V : System X A l) (free : Finset X)
    (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (E : ∀ y,Set (A (mixedParent free y))) (a : ∀ y,A (mixedParent free y)) :
    a∈(mixedSystem U V free S).restrictedSolutions E ↔
      originalRead free a∈U.restrictedSolutions (originalDomains free E) ∧
        replacementRead free a∈(replacement U V free S).restrictedSolutions (replacementDomains free E) := by
  constructor
  · rintro ⟨hsol,hdom⟩
    obtain ⟨hU,hR⟩ := (mixed_solutions_iff U V free hV S a).mp hsol
    obtain ⟨hdU,hdR⟩ := (mixed_domains_iff free E a).mp hdom
    exact ⟨⟨hU,hdU⟩,hR,hdR⟩
  · rintro ⟨⟨hU,hdU⟩,hR,hdR⟩
    exact ⟨(mixed_solutions_iff U V free hV S a).mpr ⟨hU,hR⟩,
      (mixed_domains_iff free E a).mpr ⟨hdU,hdR⟩⟩

theorem whole_solution_of_singleton_boundary (U : System X A m) (V : System X A l)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (E : ∀ y,Set (A (mixedParent free y)))
    (hsingle : ∀ x : free,(originalDomains free E x.val).Subsingleton)
    (u : ∀ x,A x) (hu : u∈U.restrictedSolutions (originalDomains free E))
    (v : ∀ z,A (parent free z))
    (hv : v∈(replacement U V free S).restrictedSolutions (replacementDomains free E)) :
    u∈(whole U V).restrictedSolutions (originalDomains free E) := by
  refine ⟨(whole_solutions_iff U V u).mpr ⟨hu.1,?_⟩,hu.2⟩
  have hbg := ((solutions_iff U V free S v).mp hv.1).2
  have hagree (x : free) : u x.val=backgroundRead free v x.val := by
    have heq : backgroundRead free v x.val=v (.inl x) := backgroundRead_free free v x
    rw [heq]
    exact hsingle x (hu.2 x.val) (hv.2 (.inl x))
  intro j
  change (fun i => u ((V.constraint j).scope i))∈_
  have heq : (fun i => u ((V.constraint j).scope i))=
      (fun i => backgroundRead free v ((V.constraint j).scope i)) :=
    funext (fun i => hagree ⟨_,hV j i⟩)
  rw [heq]
  exact hbg j

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
