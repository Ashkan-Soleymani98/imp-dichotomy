import ImpDichotomy.CSP.CollapsedAuxiliaryBodies

/-!
# The actual auxiliary body contains no double-prime name

The scope-selected prefix constraints are copied component constraints,
prime-to-auxiliary links, and old-to-prime optimal links.  Original,
double-prime-to-auxiliary, and old-to-double-prime constraints cannot
touch an internal prime name.  This is proved from all six literal
constraint-list constructors, not from a supplied incidence condition.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

def DoublePrimeName (root : Fin m) : Variable F root → Prop
  | .inr (.inl (side, _)) => side = 1
  | _ => False

theorem rename_zero_not_doublePrime (root : Fin m) (x : X) :
    ¬DoublePrimeName F root (rename F root 0 x) := by
  classical
  by_cases hx : x ∈ F.componentMinVariables root <;>
    simp [rename, DoublePrimeName, hx]

theorem rename_one_not_internal (root : Fin m) (x : X) :
    ¬InternalName F root (.inl (rename F root 1 x)) := by
  classical
  by_cases hx : x ∈ F.componentMinVariables root <;>
    simp [rename, InternalName, hx]

theorem internal_prefix_scope_not_doublePrime (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (c : Constraint (Variable F root) (fun z => A (parent F root z)))
    (hc : c ∈ constraints F root hk hcycle tables)
    (htouch : ∃ q : c.Index, InternalName F root (.inl (c.scope q))) :
    ∀ q : c.Index, ¬DoublePrimeName F root (c.scope q) := by
  simp only [constraints, List.mem_append, or_assoc] at hc
  rcases hc with hc | hc | hc | hc | hc | hc
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨q, hq⟩ := htouch
    exact (original_name_not_internal F root s ((P.constraint s).scope q) hq).elim
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
    intro q
    exact rename_zero_not_doublePrime F root _
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
    intro q
    change Fin 2 at q
    fin_cases q
    · exact rename_zero_not_doublePrime F root _
    · exact not_false
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨q, hq⟩ := htouch
    change Fin 2 at q
    fin_cases q
    · exact (rename_one_not_internal F root _ hq).elim
    · exact hq.elim
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨q, hq⟩ := htouch
    change Fin 2 at q
    fin_cases q
    · exact hq.elim
    · exact (rename_one_not_internal F root _ hq).elim
  · obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hc
    intro q
    change Fin 2 at q
    fin_cases q
    · exact not_false
    · exact rename_zero_not_doublePrime F root _

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
