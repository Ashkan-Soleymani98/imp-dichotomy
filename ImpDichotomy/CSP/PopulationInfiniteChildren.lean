import ImpDichotomy.CSP.PopulationAncestors
import Mathlib.Data.Set.Finite.Lattice

/-!
# Infinite strong components contain an infinitely reproducing parent

The maximal strength with an infinite fiber has only finitely many
stronger organisms.  Remove the actual finite birth prefix and map the
remaining infinite fiber to its actual parents.  The proved ancestor
projection places those parents in the same strong component, and finite
fiber counting supplies one parent with infinitely many reachable kids.
This is the finite-component argument inside source8.29.
-/

namespace ImpDichotomy.CSP.Population.History

variable {X : Type} (H : History X)

private theorem exists_infinite_fiber {Y : Type} (R : Set X) (hR : R.Infinite)
    (f : X → Y) (himage : (f '' R).Finite) :
    ∃ z ∈ f '' R, (R ∩ f ⁻¹' {z}).Infinite := by
  classical
  by_contra h
  apply hR
  apply Set.Finite.of_finite_fibers f himage
  intro z hz
  by_contra hnot
  exact h ⟨z, hz, hnot⟩

theorem infinite_closed_set_has_infinite_children
    (hprefix : ∀ t, Set.Finite {x : X | H.birth x ≤ t})
    (S : ℕ) (hbound : ∀ x, H.strength x ≤ S)
    (R : Set X) (hR : R.Infinite) (anchor : X)
    (hclosed : ∀ y ∈ R, H.birth anchor < H.birth y → H.parent y ∈ R) :
    ∃ z ∈ R, Set.Infinite {y : X | y ∈ R ∧ 0 < H.birth y ∧ H.parent y = z} := by
  classical
  have himage : (H.strength '' R).Finite := (Set.finite_le_nat S).subset (by
    rintro s ⟨x, _, rfl⟩
    exact hbound x)
  obtain ⟨s₀, hsimage, hsinf⟩ := exists_infinite_fiber R hR H.strength himage
  let levels : Set ℕ := {s | s ≤ S ∧ (R ∩ H.strength ⁻¹' {s}).Infinite}
  have hlevels : levels.Finite := (Set.finite_le_nat S).subset (fun _ h => h.1)
  have hlevelne : levels.Nonempty := by
    obtain ⟨x, _, hxs⟩ := hsimage
    exact ⟨s₀, ⟨hxs ▸ hbound x, hsinf⟩⟩
  obtain ⟨s, hs, hmax⟩ := Set.exists_max_image levels id hlevels hlevelne
  let high : Set X := {x | x ∈ R ∧ s < H.strength x}
  have hhigh : high.Finite := by
    apply Set.Finite.of_finite_fibers H.strength
      ((Set.finite_le_nat S).subset (by rintro i ⟨x, _, rfl⟩; exact hbound x))
    intro i hi
    obtain ⟨x, hx, hxi⟩ := hi
    have hifinite : (R ∩ H.strength ⁻¹' {i}).Finite := by
      by_contra hinf
      have hil : i ∈ levels := ⟨hxi ▸ hbound x, hinf⟩
      have himax := hmax i hil
      have hsi : s < i := hxi ▸ hx.2
      change i ≤ s at himax
      omega
    exact hifinite.subset (by rintro y ⟨hy, hyi⟩; exact ⟨hy.1, hyi⟩)
  let late : Set X := (R ∩ H.strength ⁻¹' {s}) \ {x | H.birth x ≤ H.birth anchor}
  have hlate : late.Infinite := hs.2.diff (hprefix (H.birth anchor))
  have hparents : H.parent '' late ⊆ high := by
    rintro z ⟨y, hy, rfl⟩
    have hage : H.birth anchor < H.birth y := by
      have hnot : ¬H.birth y ≤ H.birth anchor := hy.2
      omega
    have hsy : H.strength y = s := hy.1.2
    exact ⟨hclosed y hy.1.1 hage, hsy ▸ H.parent_strength y (by omega)⟩
  obtain ⟨z, hz, hfiber⟩ := exists_infinite_fiber late hlate H.parent (hhigh.subset hparents)
  refine ⟨z, (hparents hz).1, hfiber.mono ?_⟩
  rintro y ⟨hy, hyz⟩
  have hage : H.birth anchor < H.birth y := by
    have hnot : ¬H.birth y ≤ H.birth anchor := hy.2
    omega
  exact ⟨hy.1.1, by omega, hyz⟩

def componentAbove (s : ℕ) (x : X) : Set X := {y | H.ReachableAbove s x y}

def childrenAbove (s : ℕ) (x : X) : Set X :=
  {y | 0 < H.birth y ∧ H.parent y = x ∧ H.ReachableAbove s x y}

theorem infinite_component_has_infinite_children
    (hprefix : ∀ t, Set.Finite {x : X | H.birth x ≤ t})
    (S : ℕ) (hbound : ∀ x, H.strength x ≤ S)
    {s : ℕ} {x : X} (hcomponent : (H.componentAbove s x).Infinite) :
    ∃ z ∈ H.componentAbove s x, (H.childrenAbove s z).Infinite := by
  obtain ⟨z, hz, hchildren⟩ := H.infinite_closed_set_has_infinite_children hprefix S hbound
    (H.componentAbove s x) hcomponent x (fun _ hy hage => ReachableAbove.parent_of_older H hy hage)
  refine ⟨z, hz, hchildren.mono ?_⟩
  rintro y ⟨hy, hborn, hparent⟩
  exact ⟨hborn, hparent, ReachableAbove.trans H (ReachableAbove.symm H hz) hy⟩

theorem component_finite_of_no_infinite_children
    (hprefix : ∀ t, Set.Finite {x : X | H.birth x ≤ t})
    (S : ℕ) (hbound : ∀ x, H.strength x ≤ S) (s : ℕ)
    (hchildren : ∀ z, (H.childrenAbove s z).Finite) (x : X) :
    (H.componentAbove s x).Finite := by
  by_contra hcomponent
  obtain ⟨z, _, hz⟩ := H.infinite_component_has_infinite_children hprefix S hbound hcomponent
  exact hz (hchildren z)

end ImpDichotomy.CSP.Population.History
