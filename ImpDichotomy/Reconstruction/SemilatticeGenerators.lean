import ImpDichotomy.Reconstruction.SemilatticeProjections
import ImpDichotomy.Algebra.Subalgebras
import ImpDichotomy.Algorithm.FiniteIndicatorIndices

/-! # Projection samples generate the correct semilattice evaluation space

These are the sampling and closure semantics of Supplement B.2. The finite
choice theorem and cardinality bound do not assert a binary runtime.
-/

namespace ImpDichotomy.Reconstruction.Semilattice

open scoped Classical BigOperators

variable {X D : Type} [Fintype X] [Fintype D] [SemilatticeInf D]

def meetOperation (a : Fin 2 → X → D) : X → D := a 0⊓a 1

def meetGenerated (G : Set (X → D)) : Set (X → D) := Algebra.generated meetOperation G

def CoversProjections (r : ℕ) (R G : Set (X → D)) : Prop :=
  ∀ (U : Finset X),U.card≤r → ∀ φ∈R,∃ g∈G,∀ x∈U,g x=φ x

theorem subset_meetGenerated (G : Set (X → D)) : G⊆meetGenerated G :=
  Algebra.subset_generated meetOperation G

theorem meetGenerated_closed (G : Set (X → D)) :
    ∀ φ∈meetGenerated G,∀ ψ∈meetGenerated G,φ⊓ψ∈meetGenerated G := by
  intro φ hφ ψ hψ
  have h := Algebra.isSubuniverse_generated meetOperation G ![φ,ψ] (by
    intro i
    fin_cases i
    · exact hφ
    · exact hψ)
  exact h

theorem meetGenerated_subset (R G : Set (X → D)) (hG : G⊆R)
    (hclosed : ∀ φ∈R,∀ ψ∈R,φ⊓ψ∈R) : meetGenerated G⊆R := by
  apply Algebra.generated_le _ hG
  intro a ha
  exact hclosed (a 0) (ha 0) (a 1) (ha 1)

theorem meetGenerated_projections (r : ℕ) (R G : Set (X → D)) (hG : G⊆R)
    (hclosed : ∀ φ∈R,∀ ψ∈R,φ⊓ψ∈R) (hcover : CoversProjections r R G)
    (U : Finset X) (hU : U.card≤r) :
    relationProjection U R=relationProjection U (meetGenerated G) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨φ,hφ,rfl⟩
    obtain ⟨g,hg,hagree⟩ := hcover U hU φ hφ
    exact ⟨g,subset_meetGenerated G hg,funext (fun x => hagree x.val x.property)⟩
  · exact Set.image_mono (meetGenerated_subset R G hG hclosed)

theorem indicatorSpan_meetGenerated_eq (d : ℕ) (R G : Set (X → D)) (hG : G⊆R)
    (hclosed : ∀ φ∈R,∀ ψ∈R,φ⊓ψ∈R) (hcover : CoversProjections (d+1) R G) :
    indicatorSpan d (meetGenerated G)=indicatorSpan d R :=
  (indicatorSpan_eq_of_small_projections d R (meetGenerated G)
    (meetGenerated_subset R G hG hclosed) (meetGenerated_closed G)
    (meetGenerated_projections (d+1) R G hG hclosed hcover)).symm

theorem numericalSpan_meetGenerated_eq (d : ℕ) (label : D → ℚ) (R G : Set (X → D)) (hG : G⊆R)
    (hclosed : ∀ φ∈R,∀ ψ∈R,φ⊓ψ∈R) (hcover : CoversProjections (d+1) R G) :
    numericalSpan d label (meetGenerated G)=numericalSpan d label R :=
  numericalSpan_eq_of_indicatorSpan_eq d label _ _ (indicatorSpan_meetGenerated_eq d R G hG hclosed hcover)

theorem solutions_inf_closed (Γ : Language D)
    (hΓ : Preserves Γ (fun a : Fin 2 → D => a 0⊓a 1)) (P : Instance Γ X) :
    ∀ φ∈P.Solutions,∀ ψ∈P.Solutions,φ⊓ψ∈P.Solutions := by
  intro φ hφ ψ hψ c hc
  have h := hΓ c.symbol (fun i => (![φ,ψ] i) ∘ c.scope) (by
    intro i
    fin_cases i
    · exact hφ c hc
    · exact hψ c hc)
  exact h

theorem numericalSpan_solutions_from_sample (Γ : Language D)
    (hΓ : Preserves Γ (fun a : Fin 2 → D => a 0⊓a 1)) (P : Instance Γ X)
    (d : ℕ) (label : D → ℚ) (G : Set (X → D)) (hG : G⊆P.Solutions)
    (hcover : CoversProjections (d+1) P.Solutions G) :
    numericalSpan d label (meetGenerated G)=numericalSpan d label P.Solutions :=
  numericalSpan_meetGenerated_eq d label P.Solutions G hG (solutions_inf_closed Γ hΓ P) hcover

omit [Fintype D] [SemilatticeInf D] in
theorem exists_finite_projection_sample {n k : ℕ} (enumeration : D ≃ Fin k) (r : ℕ)
    (R : Set (Fin n → D)) :
    ∃ G : Finset (Fin n → D),
      (↑G : Set (Fin n → D))⊆R ∧ CoversProjections r R (↑G : Set (Fin n → D)) ∧
      G.card≤(∑ j : Fin (r+1),n^j.val)*(k+1)^r := by
  let I := Algorithm.IndicatorCoordinate (Fin n) D r
  let e := Algorithm.finiteIndicatorCoordinateEquiv (n := n) enumeration r
  letI : Fintype I := Fintype.ofEquiv _ e.symm
  let E := {i : I // i.2∈relationProjection i.1.val R}
  have hw : ∀ i : E,∃ φ∈R,(fun x : i.val.1.val => φ x.val)=i.val.2 := fun i => i.property
  choose point hpointR hpoint using hw
  let G : Finset (Fin n → D) := Finset.univ.image point
  refine ⟨G,?_,?_,?_⟩
  · intro φ hφ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hφ
    exact hpointR i
  · intro U hU φ hφ
    let i : E := ⟨⟨⟨U,hU⟩,fun x => φ x.val⟩,⟨φ,hφ,rfl⟩⟩
    refine ⟨point i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    intro x hx
    exact congrFun (hpoint i) ⟨x,hx⟩
  · calc
      G.card≤Fintype.card E := by simpa only [G,Finset.card_univ] using Finset.card_image_le (s := Finset.univ) (f := point)
      _ ≤ Fintype.card I := Fintype.card_subtype_le _
      _ = (Algorithm.finiteIndicatorCoordinates (n := n) enumeration r).length := by
        simpa only [Fintype.card_fin] using Fintype.card_congr e
      _ ≤ (∑ j : Fin (r+1),n^j.val)*(k+1)^r := Algorithm.finiteIndicatorCoordinates_length_le enumeration r

end ImpDichotomy.Reconstruction.Semilattice
