import ImpDichotomy.Algebra.Subalgebras
import ImpDichotomy.Reconstruction.SemilatticeGenerators

/-! # The elementary near-unanimity representation theorem in Supplement A.3 -/

namespace ImpDichotomy.Algebra

open Reconstruction
open scoped Classical BigOperators

variable {X D : Type} {k : ℕ}

def IsNearUnanimity (u : (Fin k → D) → D) : Prop :=
  ∀ (a b : D) (i : Fin k),u (Function.update (fun _ => a) i b)=a

theorem IsNearUnanimity.isIdempotent {u : (Fin k → D) → D}
    (hu : IsNearUnanimity u) (hk : 0<k) : IsIdempotent u := by
  intro a
  simpa only [Function.update_eq_self] using hu a a ⟨0,hk⟩

theorem IsNearUnanimity.isTaylor {u : (Fin k → D) → D}
    (hu : IsNearUnanimity u) (hk : 0<k) : IsTaylor u := by
  refine ⟨hu.isIdempotent hk,?_⟩
  intro i
  refine ⟨fun _ => false,fun j => decide (j=i),rfl,by simp,?_⟩
  intro a b
  have heq : (fun j => if decide (j=i) then b else a)=Function.update (fun _ : Fin k => a) i b := by
    funext j
    by_cases hj : j=i
    · subst j; simp
    · simp [hj]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [hu.isIdempotent hk,heq,hu a b i]

theorem IsNearUnanimity.of_agrees_except {u : (Fin k → D) → D}
    (hu : IsNearUnanimity u) (a : D) (v : Fin k → D) (i : Fin k)
    (h : ∀ j,j≠i → v j=a) : u v=a := by
  have heq : v=Function.update (fun _ => a) i (v i) := by
    funext j
    by_cases hj : j=i
    · subst j; simp
    · simpa [hj] using h j hj
  rw [heq]
  exact hu a (v i) i

theorem generated_eq_of_nearUnanimity_projections [Fintype X]
    (u : (Fin k → D) → D) (hu : IsNearUnanimity u) (hk : 0<k)
    (R G : Set (X → D)) (hR : IsSubuniverse (coordinatewise u) R) (hG : G⊆R)
    (hcover : Semilattice.CoversProjections (k-1) R G) :
    generated (coordinatewise u) G=R := by
  apply Set.Subset.antisymm (generated_le hR hG)
  intro φ hφ
  have hclosed := isSubuniverse_generated (coordinatewise u) G
  have hlocal (S : Finset X) : ∃ ψ∈generated (coordinatewise u) G,∀ x∈S,ψ x=φ x := by
    refine Finset.strongInductionOn S ?_
    intro S ih
    by_cases hsmall : S.card<k
    · obtain ⟨g,hg,hagree⟩ := hcover S (by omega) φ hφ
      exact ⟨g,subset_generated _ _ hg,hagree⟩
    · have hcard : k≤Fintype.card S := by simpa only [Fintype.card_coe] using Nat.le_of_not_gt hsmall
      let select : Fin k → S := fun i => (Fintype.equivFin S).symm (Fin.castLE hcard i)
      have hinj : Function.Injective select := by
        intro i j hij
        have h := congrArg (Fintype.equivFin S) hij
        have h' : Fin.castLE hcard i=Fin.castLE hcard j := by
          simpa only [select,Equiv.apply_symm_apply] using h
        exact Fin.ext (congrArg (fun z : Fin (Fintype.card S) => z.val) h')
      have hψ : ∀ i : Fin k,∃ ψ∈generated (coordinatewise u) G,
          ∀ x∈S.erase (select i).val,ψ x=φ x := fun i =>
        ih _ (Finset.erase_ssubset (select i).property)
      choose ψ hψgen hψagree using hψ
      refine ⟨coordinatewise u ψ,hclosed ψ hψgen,?_⟩
      intro x hx
      change u (fun i => ψ i x)=φ x
      by_cases hsel : ∃ i : Fin k,(select i).val=x
      · obtain ⟨i,hi⟩ := hsel
        apply hu.of_agrees_except (φ x) (fun j => ψ j x) i
        intro j hji
        have hne : x≠(select j).val := by
          intro hxj
          exact hji (hinj (Subtype.ext (hxj.symm.trans hi.symm)))
        exact hψagree j x (Finset.mem_erase.mpr ⟨hne,hx⟩)
      · apply hu.of_agrees_except (φ x) (fun j => ψ j x) ⟨0,hk⟩
        intro j _
        have hne : x≠(select j).val := fun hxj => hsel ⟨j,hxj.symm⟩
        exact hψagree j x (Finset.mem_erase.mpr ⟨hne,hx⟩)
  obtain ⟨ψ,hψ,hagree⟩ := hlocal Finset.univ
  have heq : ψ=φ := funext (fun x => hagree x (Finset.mem_univ _))
  exact heq ▸ hψ

theorem exists_small_nearUnanimity_generators [Fintype D] {q : ℕ} (enumeration : D ≃ Fin q)
    (n : ℕ) (u : (Fin k → D) → D) (hu : IsNearUnanimity u) (hk : 0<k)
    (R : Set (Fin n → D)) (hR : IsSubuniverse (coordinatewise u) R) :
    ∃ G : Finset (Fin n → D),(↑G : Set (Fin n → D))⊆R ∧
      generated (coordinatewise u) (↑G : Set (Fin n → D))=R ∧
      G.card≤(∑ j : Fin (k-1+1),n^j.val)*(q+1)^(k-1) := by
  obtain ⟨G,hG,hcover,hcard⟩ := Semilattice.exists_finite_projection_sample enumeration (k-1) R
  exact ⟨G,hG,generated_eq_of_nearUnanimity_projections u hu hk R (↑G : Set (Fin n → D)) hR hG hcover,hcard⟩

end ImpDichotomy.Algebra
