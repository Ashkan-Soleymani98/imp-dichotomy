import ImpDichotomy.CSP.NativeCoordinateStability
import ImpDichotomy.CSP.ReflexiveBinaryForks

/-!
# Ordered binary pp boundaries and actual finite-scope projections

Two injectively named free variables are retained in their source order.
Their actual witness relation has exactly the corresponding native
coordinate fork.  Rectangularity and stability transfer by concrete tuple
witnesses; no reindexing or projection-correctness premise is assumed.
-/

namespace ImpDichotomy.CSP.Relations.BinaryBoundary

open Algebra

variable {X D : Type} {k : ℕ} [DecidableEq X]

def image (f : Fin 2 → X) : Finset X := {f 0, f 1}
def first (f : Fin 2 → X) : image f := ⟨f 0, by simp [image]⟩
def second (f : Fin 2 → X) : image f := ⟨f 1, by simp [image]⟩

def relation (R : Set (X → D)) (f : Fin 2 → X) : Set (Fin 2 → D) :=
  {t | ∃ s ∈ R, ∀ i, s (f i) = t i}

theorem second_ne_first {f : Fin 2 → X} (hf : Function.Injective f) : second f ≠ first f :=
  fun h => (by decide : (1 : Fin 2) ≠ 0) (hf (congrArg Subtype.val h))

theorem coordinateFork_iff {R : Set (X → D)} (f : Fin 2 → X) (hf : Function.Injective f) (a b : D) :
    (a, b) ∈ coordinateFork (relation R f) 0 ↔
      (a, b) ∈ coordinateFork (projectRelation R (image f)) (first f) := by
  constructor
  · rintro ⟨t, ⟨s, hs, hsf⟩, hti, u, hu, huf⟩
    have hsi : s (f 0) = a := (hsf 0).trans hti
    have hui : u (f 0) = b := (huf 0).trans (Function.update_self _ _ _)
    have hother : ∀ j : image f, j ≠ first f → s j.val = u j.val := by
      intro j hj
      have hcases : j.val = f 0 ∨ j.val = f 1 := by simpa only [image, Finset.mem_insert,
        Finset.mem_singleton] using j.property
      rcases hcases with h | h
      · exact False.elim (hj (Subtype.ext h))
      · rw [h]
        have h := huf 1
        rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h
        exact (hsf 1).trans h.symm
    have h := coordinateFork_of_tuples (R := projectRelation R (image f))
      (a := restrictTuple (image f) s) (b := restrictTuple (image f) u)
      ⟨s, hs, rfl⟩ ⟨u, hu, rfl⟩ hother
    simpa only [restrictTuple, first, hsi, hui] using h
  · rintro ⟨t, ⟨s, hs, hst⟩, hti, u, hu, hut⟩
    have hsi : s (f 0) = a := (congrFun hst (first f)).trans hti
    have hui : u (f 0) = b := (congrFun hut (first f)).trans (Function.update_self _ _ _)
    have huj : u (f 1) = s (f 1) := by
      have h := congrFun hut (second f)
      rw [Function.update_of_ne (second_ne_first hf)] at h
      exact h.trans (congrFun hst (second f)).symm
    refine ⟨(fun i => s (f i)), ⟨s, hs, fun _ => rfl⟩, hsi, u, hu, ?_⟩
    intro i
    fin_cases i
    · simpa only [Function.update_self] using hui
    · simpa only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] using huj

theorem rectangular_projection_of_relation {R : Set (X → D)} (f : Fin 2 → X)
    (hf : Function.Injective f) (hrect : RectangularAt (relation R f) 0) :
    RectangularAt (projectRelation R (image f)) (first f) := by
  rintro t ⟨s, hs, hst⟩ b hfork
  have hsi : s (f 0) = t (first f) := congrFun hst (first f)
  have hfork' : (s (f 0), b) ∈ coordinateFork (relation R f) 0 :=
    (coordinateFork_iff f hf _ _).mpr (hsi.symm ▸ hfork)
  obtain ⟨u, hu, huf⟩ := hrect (fun i => s (f i)) ⟨s, hs, fun _ => rfl⟩ b hfork'
  refine ⟨u, hu, ?_⟩
  funext j
  have hcases : j.val = f 0 ∨ j.val = f 1 := by simpa only [image, Finset.mem_insert,
    Finset.mem_singleton] using j.property
  rcases hcases with h | h
  · have hj : j = first f := Subtype.ext h
    subst j
    change u (f 0) = Function.update t (first f) b (first f)
    simpa only [Function.update_self] using huf 0
  · have hj : j = second f := Subtype.ext h
    subst j
    rw [Function.update_of_ne (second_ne_first hf)]
    have h' := huf 1
    rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h'
    exact h'.trans (congrFun hst (second f))

theorem relation_stableAt {R : Set (X → D)} (f : Fin 2 → X) (hf : Function.Injective f)
    {σ : Set (D × D)} (hstable : StableAt R (f 0) σ) : StableAt (relation R f) 0 σ := by
  rintro t ⟨s, hs, hsf⟩ b hab
  refine ⟨Function.update s (f 0) b, hstable s hs b ((hsf 0).symm ▸ hab), ?_⟩
  intro i
  fin_cases i
  · change Function.update s (f 0) b (f 0) = Function.update t (0 : Fin 2) b 0
    simp only [Function.update_self]
  · have hne : f 1 ≠ f 0 := fun h => (by decide : (1 : Fin 2) ≠ 0) (hf h)
    change Function.update s (f 0) b (f 1) = Function.update t (0 : Fin 2) b 1
    rw [Function.update_of_ne hne, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    exact hsf 1

end ImpDichotomy.CSP.Relations.BinaryBoundary
