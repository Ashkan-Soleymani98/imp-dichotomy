import ImpDichotomy.CSP.ScopedInstance

/-! # Physical scoped-table predicates on a displayed containing variable set -/

namespace ImpDichotomy.CSP.ScopedConstraint

variable {X D : Type} [DecidableEq X] [DecidableEq D]

def predicateOn (c : ScopedConstraint X D) (V : Finset X) (hscope : c.scope ⊆ V) : Set (V → D) :=
  {a | (fun x : c.scope => a ⟨x.val, hscope x.property⟩) ∈ c.table}

theorem predicateOn_congr {c d : ScopedConstraint X D} (heq : c = d)
    (V : Finset X) (hc : c.scope ⊆ V) (hd : d.scope ⊆ V) :
    c.predicateOn V hc = d.predicateOn V hd := by cases heq; rfl

theorem project_mem_predicateOn (c : ScopedConstraint X D) (V : Finset X) (hscope : c.scope ⊆ V)
    (domains : Domains X D) (S : Finset X) {a : V → D}
    (haD : ∀ x, a x ∈ domains x.val) (ha : a ∈ c.predicateOn V hscope) :
    a ∈ (c.project domains S).predicateOn V (fun _ h => hscope (Finset.mem_inter.mp h).1) := by
  apply (c.mem_project_table domains S _).mpr
  exact ⟨fun x => a ⟨x.val, hscope x.property⟩, ha, fun x => haD _, fun _ => rfl⟩

end ImpDichotomy.CSP.ScopedConstraint
