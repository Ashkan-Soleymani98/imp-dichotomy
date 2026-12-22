import ImpDichotomy.CSP.NativeSubdirectSolutions
import ImpDichotomy.Algebra.RelativeSubalgebras

/-! # Actual finite original domains from closed relative-domain families -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra

variable {X D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D}

noncomputable def ClosedDomains.ofRelativeFamily (B : ClosedDomains (X := X) w)
    (E : ∀ x, Set (B.domains x : Set D))
    (hE : ∀ x, IsSubuniverse (B.operation x) (E x)) : ClosedDomains (X := X) w := by
  classical
  exact {
    domains := fun x => (Subtype.val '' E x).toFinset
    closed := fun x => by
      simpa only [Set.coe_toFinset] using relativeLift_closed (B.closed x) (hE x)
  }

theorem ClosedDomains.ofRelativeFamily_subset (B : ClosedDomains (X := X) w)
    (E : ∀ x, Set (B.domains x : Set D))
    (hE : ∀ x, IsSubuniverse (B.operation x) (E x)) :
    B.subset (B.ofRelativeFamily E hE) := by
  classical
  intro x a ha
  obtain ⟨b, _, rfl⟩ := Set.mem_toFinset.mp ha
  exact b.property

theorem ClosedDomains.relative_ofRelativeFamily (B : ClosedDomains (X := X) w)
    (E : ∀ x, Set (B.domains x : Set D))
    (hE : ∀ x, IsSubuniverse (B.operation x) (E x)) (x : X) :
    B.relative (B.ofRelativeFamily E hE) x = E x := by
  classical
  ext a
  change a.val ∈ (Subtype.val '' E x).toFinset ↔ a ∈ E x
  rw [Set.mem_toFinset, mem_relativeLift]

theorem ClosedDomains.ofRelativeFamily_nonempty (B : ClosedDomains (X := X) w)
    (E : ∀ x, Set (B.domains x : Set D))
    (hE : ∀ x, IsSubuniverse (B.operation x) (E x)) (hne : ∀ x, (E x).Nonempty) :
    ∀ x, ((B.ofRelativeFamily E hE).domains x).Nonempty := by
  intro x
  obtain ⟨a, ha⟩ := hne x
  have ha' : a ∈ B.relative (B.ofRelativeFamily E hE) x :=
    Eq.mp (congrArg (fun S : Set (B.domains x : Set D) => a ∈ S)
      (B.relative_ofRelativeFamily E hE x).symm) ha
  exact ⟨a.val, ha'⟩

end ImpDichotomy.CSP.ScopedInstance

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra ScopedInstance Relations

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m : ℕ} {w : (Fin r → D) → D}

theorem System.toScoped_subdirect_of_relativeFamily
    (B : ClosedDomains (X := X) w)
    (P : System X (fun x => (B.domains x : Set D)) m)
    (E : ∀ x, Set (B.domains x : Set D))
    (hE : ∀ x, IsSubuniverse (B.operation x) (E x))
    (hsub : IsSubdirectRelation (P.restrictDomains E).Solutions) :
    (P.toScoped.withDomains (B.ofRelativeFamily E hE).domains).HasSubdirectSolutions := by
  intro x a ha
  let a' : (B.domains x.val : Set D) := ⟨a, B.ofRelativeFamily_subset E hE x.val ha⟩
  have haE : a' ∈ E x.val := (B.relative_ofRelativeFamily E hE x.val) ▸ ha
  obtain ⟨φ, hφ, hφx⟩ := hsub x.val ⟨a',haE⟩
  let ψ : ∀ y, (B.domains y : Set D) := fun y => (φ y).val
  have hψ : ψ ∈ P.Solutions := hφ
  refine ⟨P.toScopedAssignment ψ, ⟨?_, ((P.toScoped_solution_iff ψ).mpr hψ).2⟩, ?_⟩
  · intro y
    exact Eq.mp (congrArg (fun S : Set (B.domains y.val : Set D) => ψ y.val ∈ S)
      (B.relative_ofRelativeFamily E hE y.val).symm) (φ y.val).property
  · exact congrArg (fun b : E x.val => b.val.val) hφx

end ImpDichotomy.CSP.Heterogeneous
