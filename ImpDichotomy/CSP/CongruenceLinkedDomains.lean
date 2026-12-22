import ImpDichotomy.CSP.LinkedQuotientLabels
import ImpDichotomy.CSP.NativeSubdirectSolutions

/-! # Actual domains linked to one root congruence class

These are the first domains in Zhuk Theorem 9.4. Unused variables retain
their carriers. Actual full solutions in this class union give a subdirect
solution set, with unused coordinates handled by actual updates.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m r : ℕ} {P : System X A m}
    {w : ∀ x, (Fin r → A x) → A x}

def System.congruenceLinkedDomain (P : System X A m) {x : X}
    (c : OperationCongruence (w x)) (a : A x) (y : X) : Set (A y) :=
  {b | ∃ a', c.setoid.r a a' ∧ (a',b) ∈ P.LinkedPairs x y}

noncomputable def System.activeCongruenceLinkedDomain (P : System X A m) {x : X}
    (c : OperationCongruence (w x)) (a : A x) (y : X) : Set (A y) := by
  classical
  exact if P.Occurs y then P.congruenceLinkedDomain c a y else Set.univ

theorem System.activeCongruenceLinkedDomain_of_occurs {x y : X}
    (c : OperationCongruence (w x)) (a : A x) (hy : P.Occurs y) :
    P.activeCongruenceLinkedDomain c a y = P.congruenceLinkedDomain c a y := by
  classical
  exact if_pos hy

theorem System.congruenceLinkedDomain_self {x : X}
    (c : OperationCongruence (w x))
    (hc : ∀ b b', (b,b') ∈ P.LinkedPairs x x → c.setoid.r b b') (a : A x) :
    P.congruenceLinkedDomain c a x = {b | c.setoid.r a b} := by
  ext b
  constructor
  · rintro ⟨a', haa', ha'b⟩
    exact c.setoid.trans haa' (hc _ _ ha'b)
  · intro hab
    exact ⟨b, hab, P.linkedPairs_refl x b⟩

theorem System.congruenceLinkedDomain_closed [∀ x, Finite (A x)]
    (hP : P.PreservedBy w) (hr : 0 < r) (hcycle : P.IsPathCycleConsistent)
    (hw : ∀ y, IsIdempotent (w y)) {x : X} (c : OperationCongruence (w x)) (a : A x) (y : X) :
    IsSubuniverse (w y) (P.congruenceLinkedDomain c a y) := by
  classical
  intro b hb
  choose a' haa' ha'b using hb
  refine ⟨w x a', ?_, P.linkedPairs_compatible hP hr hcycle a' b ha'b⟩
  have h := c.compatible (fun _ => a) a' haa'
  simpa only [hw x a] using h

theorem System.activeCongruenceLinkedDomain_closed [∀ x, Finite (A x)]
    (hP : P.PreservedBy w) (hr : 0 < r) (hcycle : P.IsPathCycleConsistent)
    (hw : ∀ y, IsIdempotent (w y)) {x : X} (c : OperationCongruence (w x)) (a : A x) (y : X) :
    IsSubuniverse (w y) (P.activeCongruenceLinkedDomain c a y) := by
  classical
  unfold System.activeCongruenceLinkedDomain
  split_ifs
  · exact P.congruenceLinkedDomain_closed hP hr hcycle hw c a y
  · exact isSubuniverse_univ _

theorem System.congruenceLinkedDomain_mem_of_linked {x y z : X}
    (c : OperationCongruence (w x)) (a : A x) {b : A y} {d : A z}
    (hb : b ∈ P.congruenceLinkedDomain c a y) (hbd : (b,d) ∈ P.LinkedPairs y z) :
    d ∈ P.congruenceLinkedDomain c a z := by
  obtain ⟨a', haa', ha'b⟩ := hb
  exact ⟨a', haa', P.linkedPairs_trans ha'b hbd⟩

theorem System.solution_mem_activeCongruenceLinkedDomain
    (hpaths : ∀ {y z}, P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {φ : ∀ y, A y} (hφ : φ ∈ P.Solutions)
    {x : X} (c : OperationCongruence (w x)) (a : A x) {y : X} (hy : P.Occurs y)
    (hcy : φ y ∈ P.activeCongruenceLinkedDomain c a y) :
    ∀ z, φ z ∈ P.activeCongruenceLinkedDomain c a z := by
  intro z
  classical
  by_cases hz : P.Occurs z
  · rw [P.activeCongruenceLinkedDomain_of_occurs c a hz]
    rw [P.activeCongruenceLinkedDomain_of_occurs c a hy] at hcy
    obtain ⟨path⟩ := hpaths hy hz
    exact P.congruenceLinkedDomain_mem_of_linked c a hcy (P.solution_mem_linkedDomain hφ path)
  · simp only [System.activeCongruenceLinkedDomain, if_neg hz, Set.mem_univ]

theorem System.activeCongruenceLinkedDomain_subdirect_solutions
    (hP : IsSubdirectRelation P.Solutions)
    (hpaths : ∀ {y z}, P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : X} (hx : P.Occurs x) (c : OperationCongruence (w x)) (a : A x) :
    IsSubdirectRelation (P.restrictDomains (P.activeCongruenceLinkedDomain c a)).Solutions := by
  classical
  intro y b
  by_cases hy : P.Occurs y
  · obtain ⟨φ, hφ, hφy⟩ := hP y b.val
    have hC : ∀ z, φ z ∈ P.activeCongruenceLinkedDomain c a z :=
      P.solution_mem_activeCongruenceLinkedDomain hpaths hφ c a hy (hφy.symm ▸ b.property)
    exact ⟨fun z => ⟨φ z, hC z⟩, hφ, Subtype.ext hφy⟩
  · obtain ⟨φ, hφ, hφx⟩ := hP x a
    let ψ := Function.update φ y b.val
    have hψ : ψ ∈ P.Solutions := P.solution_update_of_not_occurs hφ hy b.val
    have hψx : ψ x = a := by
      have hxy : x ≠ y := fun h => hy (h ▸ hx)
      simpa only [ψ, Function.update_of_ne hxy] using hφx
    have hC : ∀ z, ψ z ∈ P.activeCongruenceLinkedDomain c a z :=
      P.solution_mem_activeCongruenceLinkedDomain hpaths hψ c a hx (by
        rw [hψx, P.activeCongruenceLinkedDomain_of_occurs c a hx]
        exact ⟨a, c.setoid.refl a, P.linkedPairs_refl x a⟩)
    exact ⟨fun z => ⟨ψ z, hC z⟩, hψ, Subtype.ext (by simp [ψ])⟩

end ImpDichotomy.CSP.Heterogeneous
