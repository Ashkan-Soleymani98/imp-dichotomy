import ImpDichotomy.CSP.NativeParallelogramDomains
import ImpDichotomy.CSP.HeterogeneousRenaming
import ImpDichotomy.CSP.NativeEmbeddedConstraints

/-! # Changing only the carrier coordinates of literal three-copy systems -/

namespace ImpDichotomy.CSP.Heterogeneous.CarrierCoordinates

open Relations NativeParallelogram

variable {X : Type} [DecidableEq X] {A B : X → Type} {m l : ℕ}

def system (e : ∀ x,A x≃B x) (P : System X A m) : System X B m :=
  ⟨fun j => (P.constraint j).mapVariables id e⟩

theorem solutions_iff (e : ∀ x,A x≃B x) (P : System X A m) (a : ∀ x,B x) :
    a∈(system e P).Solutions ↔ (fun x => (e x).symm (a x))∈P.Solutions := Iff.rfl

def boundaryValues (e : ∀ x,A x≃B x) (D : ∀ x,Set (B x)) (free : Finset X)
    (a : ∀ x : free,{u : A x.val | e x.val u∈D x.val}) : ∀ x : free,D x.val :=
  fun x => ⟨e x.val (a x).val,(a x).property⟩

theorem boundaryValues_corner (e : ∀ x,A x≃B x) (D : ∀ x,Set (B x)) (free : Finset X)
    (S : Set free) [DecidablePred (fun x => x∈S)]
    (a b : ∀ x : free,{u : A x.val | e x.val u∈D x.val}) (k : Fin 3) :
    boundaryValues e D free (corner (A := fun x => {u : A x | e x u∈D x}) free S a b k)=
      corner (A := fun x => D x) free S (boundaryValues e D free a) (boundaryValues e D free b) k := by
  funext x
  apply Subtype.ext
  fin_cases k <;> by_cases hx : x∈S <;> simp [boundaryValues,corner,splice,hx]

theorem boundary_mem (e : ∀ x,A x≃B x) (P : System X A m) (D : ∀ x,Set (B x))
    (free : Finset X) (a : ∀ x : free,{u : A x.val | e x.val u∈D x.val})
    (ha : a∈LinearTags.reducedBoundary P (fun x => e x ⁻¹' D x) free) :
    boundaryValues e D free a∈LinearTags.reducedBoundary (system e P) D free := by
  obtain ⟨u,hu,hufree⟩ := (reducedBoundary_iff P (fun x => e x ⁻¹' D x) free a).mp ha
  apply (reducedBoundary_iff _ _ _ _).mpr
  refine ⟨fun x => e x (u x),⟨?_,hu.2⟩,?_⟩
  · apply (solutions_iff e P _).mpr
    simpa only [Equiv.symm_apply_apply] using hu.1
  · intro x
    exact congrArg (e x.val) (hufree x)

theorem replacement_satisfiable_of_equivalences
    (e : ∀ x,A x≃B x) (U : System X A m) (V : System X A l)
    (D : ∀ x,Set (B x)) (free : Finset X)
    (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (hne : ((replacement U V free S).restrictedSolutions
      (fun z => e (parent free z) ⁻¹' D (parent free z))).Nonempty) :
    ((replacement (system e U) (system e V) free S).restrictedSolutions
      (fun z => D (parent free z))).Nonempty := by
  obtain ⟨a,ha,b,hab,hba,hb⟩ := (restricted_satisfiable_iff U V (fun x => e x ⁻¹' D x) free hV S).mp hne
  have hcorner (k : Fin 3) :
      corner (A := fun x => D x) free S
        (boundaryValues e D free a) (boundaryValues e D free b) k∈
      LinearTags.reducedBoundary (system e U) D free := by
    rw [←boundaryValues_corner]
    apply boundary_mem e U D free
    fin_cases k
    · exact hab
    · exact hba
    · exact hb
  apply (restricted_satisfiable_iff (system e U) (system e V) D free hV S).mpr
  exact ⟨boundaryValues e D free a,boundary_mem e V D free a ha,
    boundaryValues e D free b,hcorner 0,hcorner 1,hcorner 2⟩

end ImpDichotomy.CSP.Heterogeneous.CarrierCoordinates
