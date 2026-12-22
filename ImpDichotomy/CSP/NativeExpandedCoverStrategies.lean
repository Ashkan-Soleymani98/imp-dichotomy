import ImpDichotomy.CSP.NativeScopedSupportReadback
import ImpDichotomy.CSP.ExpandedDomainRows
import ImpDichotomy.CSP.CopiedReductions

/-!
# Actual copied strategies directly on finite native expanded covers

The source physical tables are read back to literal coherent native rows.
This avoids replacing the source native system by an assumed canonical
domain-system identification. Actual surjectivity retains properness and
each actual fixed-term/minimal certificate is copied unchanged.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {r m l : ℕ} {w : (Fin r → D) → D}
    {A : X → Finset D} {P : System X (fun x => (A x : Set D)) m}

def nativeCoverStrategy (S : ReductionStrategy P.toScoped w) (parent : Y → X)
    (Q : System Y (fun y => (A (parent y) : Set D)) l)
    (hcover : ExpandedCovering P parent Q)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (honto : Function.Surjective parent) : ReductionStrategy Q.toScoped w where
  length := S.length
  stages := fun j => (S.stages j).copy parent
  initial := by
    change (S.stages 0).domains ∘ parent=A ∘ parent
    rw [S.initial]
    rfl
  kinds := S.kinds
  step := fun i => (S.step i).copy parent (fun _ _ => Finset.mem_univ _)
  proper := by
    intro i
    apply (S.proper i).copy_of_parent_surjective parent
    intro x hx
    obtain ⟨y,hy⟩ := honto x
    exact ⟨y,Finset.mem_univ _,hy⟩
  oneConsistent := by
    intro j
    have hsub : ∀ x,(S.stages j).domains x⊆A x := S.stage_subset_original j
    have hne : ∀ x,({a : (A x : Set D) | a.val∈(S.stages j).domains x}).Nonempty := by
      intro x
      obtain ⟨a,ha⟩ := S.nonempty j x (Finset.mem_univ _)
      exact ⟨⟨a,hsub x ha⟩,ha⟩
    apply Q.toScoped_withDomains_oneConsistent _ (fun y => hsub (parent y))
    exact hcover.oneConsistentOn hinj _ hne
      (P.oneConsistentOn_of_toScoped_withDomains _ (S.oneConsistent j))
  nonempty := fun j y _ => S.nonempty j (parent y) (Finset.mem_univ _)
  nullary := by
    have hsub : ∀ x,(S.stages 0).domains x⊆A x := S.stage_subset_original 0
    have hne : ∀ x,({a : (A x : Set D) | a.val∈(S.stages 0).domains x}).Nonempty := by
      intro x
      obtain ⟨a,ha⟩ := S.nonempty 0 x (Finset.mem_univ _)
      exact ⟨⟨a,hsub x ha⟩,ha⟩
    have hrows := hcover.rowsOn hinj _ hne
      (P.rows_of_toScoped_consistency _ (S.oneConsistent 0) (S.nonempty 0) S.nullary)
    apply Q.toScoped_nullaryFeasible_of_rows
    intro j
    obtain ⟨t,ht,hcoh,_⟩ := hrows j
    exact ⟨t,ht,hcoh⟩

theorem nativeCoverStrategy_minimal (S : ReductionStrategy P.toScoped w) (hS : S.IsMinimal)
    (parent : Y → X) (Q : System Y (fun y => (A (parent y) : Set D)) l)
    (hcover : ExpandedCovering P parent Q) (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (honto : Function.Surjective parent) :
    (S.nativeCoverStrategy parent Q hcover hinj honto).IsMinimal :=
  fun i => (hS i).copy parent (fun _ _ => Finset.mem_univ _)

@[simp] theorem nativeCoverStrategy_stages (S : ReductionStrategy P.toScoped w)
    (parent : Y → X) (Q : System Y (fun y => (A (parent y) : Set D)) l)
    (hcover : ExpandedCovering P parent Q) (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (honto : Function.Surjective parent) (j : Fin (S.length+1)) :
    (S.nativeCoverStrategy parent Q hcover hinj honto).stages j=(S.stages j).copy parent := rfl

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
