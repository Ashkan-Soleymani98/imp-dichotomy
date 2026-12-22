import ImpDichotomy.CSP.CongruenceCopyStability
import ImpDichotomy.CSP.TaggedLinearProjection

/-!
# Actual copied-template fork inclusions in source9.11

Diagonal original solutions and the switched tuple (y,x,y) pull back to
each actual copied presentation.  They give d∩e inside its first boundary
fork.  For the linear modification the same two original solutions and
fixed tags give d∩e∩linearKernel inside the actual tagged first fork.
-/

namespace ImpDichotomy.CSP.CongruenceMerge

open Algebra AlgebraicReductions Relations OrbitCover

variable {D : Type} [Fintype D] {k : ℕ} {w : (Fin k → D) → D}

theorem copied_boundary_reflexive (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) (a : D) :
    (fun _ => a) ∈ BinaryBoundary.relation C.problem.Solutions C.free :=
  ⟨fun _ => a, copied_constant_solution c d e C a, fun _ => rfl⟩

theorem copied_boundary_closed (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) :
    IsSubuniverse (Relations.productOperation (fun _ : Fin 2 => w))
      (BinaryBoundary.relation C.problem.Solutions C.free) := by
  classical
  intro rows hrows
  choose s hs hfree using hrows
  exact ⟨Relations.productOperation (fun _ => w) s, copied_preserved c d e C s hs,
    fun i => congrArg w (funext (fun q => hfree q i))⟩

theorem switched_solution (c d e : OperationCongruence w) {x y : D}
    (hd : d.setoid.r x y) (he : e.setoid.r x y) :
    (![y, x, y] : Fin 3 → D) ∈ (problem c d e).Solutions :=
  (solutions_iff c d e _).mpr ⟨c.setoid.refl y, hd, he⟩

theorem copied_boundary_switched (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) {x y : D}
    (hd : d.setoid.r x y) (he : e.setoid.r x y) :
    (![y, x] : Fin 2 → D) ∈ BinaryBoundary.relation C.problem.Solutions C.free := by
  refine ⟨(![y, x, y] : Fin 3 → D) ∘ C.parent, C.solution_pullback (switched_solution c d e hd he), ?_⟩
  intro i
  change (![y, x, y] : Fin 3 → D) (C.parent (C.free i)) = (![y, x] : Fin 2 → D) i
  rw [C.parent_free]
  fin_cases i <;> rfl

theorem copied_boundary_fork_intersection (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) {x y : D}
    (hd : d.setoid.r x y) (he : e.setoid.r x y) :
    (x, y) ∈ coordinateFork (BinaryBoundary.relation C.problem.Solutions C.free) 0 := by
  refine ⟨fun _ => x, copied_boundary_reflexive c d e C x, rfl, ?_⟩
  have heq : Function.update (fun _ : Fin 2 => x) 0 y = ![y, x] := by
    funext i
    fin_cases i <;> simp
  rw [heq]
  exact copied_boundary_switched c d e C hd he

theorem copied_intersection_le_of_excluded_cover (c d e : OperationCongruence w)
    (hc : IsIrreducibleCongruence c) (C : Presentation (problem c d e) boundary)
    [DecidableEq C.carrier] {a b : D}
    (hab : (a, b) ∈ chosenStableCover hc)
    (hnot : (a, b) ∉ coordinateFork (BinaryBoundary.relation C.problem.Solutions C.free) 0) :
    ∀ x y, d.setoid.r x y → e.setoid.r x y → c.setoid.r x y := by
  have hfork := (copied_boundary_first_stable c d e C).fork_eq_of_excluded_cover hc
    (copied_boundary_closed c d e C) (subdirect_of_binary_reflexive (copied_boundary_reflexive c d e C)) hab hnot
  intro x y hd he
  have h := copied_boundary_fork_intersection c d e C hd he
  rwa [hfork] at h

theorem copied_tagged_fork_intersection (c d e : OperationCongruence w)
    (C : Presentation (problem c d e) boundary) [DecidableEq C.carrier] {x y : D}
    (hd : d.setoid.r x y) (he : e.setoid.r x y) (hlin : (linearKernel w).setoid.r x y) :
    (x, y) ∈ coordinateFork (linearTaggedProjection (fun _ : C.carrier => w) C.problem.Solutions
      (BinaryBoundary.image C.free)) (C.free 0) := by
  let phi : Fin 3 → D := ![y, x, y]
  have hphi : phi ∈ (problem c d e).Solutions := switched_solution c d e hd he
  have hother : C.free 1 ≠ C.free 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (copied_free_injective c d e C h)
  refine ⟨fun _ => x, subset_linearTaggedProjection _ _ _ (copied_constant_solution c d e C x), rfl, ?_⟩
  refine ⟨phi ∘ C.parent, C.solution_pullback hphi, ?_, ?_⟩
  · intro z hz
    have hz' : z = C.free 0 ∨ z = C.free 1 := by
      simpa only [BinaryBoundary.image, Finset.mem_insert, Finset.mem_singleton] using hz
    rcases hz' with rfl | rfl
    · rw [Function.update_self]
      change phi (C.parent (C.free 0)) = y
      rw [C.parent_free]
      rfl
    · rw [Function.update_of_ne hother]
      change phi (C.parent (C.free 1)) = x
      rw [C.parent_free]
      rfl
  · intro z hz
    have hzne : z ≠ C.free 0 := fun h => hz (h ▸ (by simp [BinaryBoundary.image]))
    rw [Function.update_of_ne hzne]
    change (linearKernel w).setoid.r (phi (C.parent z)) x
    generalize hp : C.parent z = p
    fin_cases p
    · exact (linearKernel w).setoid.symm hlin
    · exact (linearKernel w).setoid.refl x
    · exact (linearKernel w).setoid.symm hlin

end ImpDichotomy.CSP.CongruenceMerge
