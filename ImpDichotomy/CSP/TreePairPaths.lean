import ImpDichotomy.CSP.TreeGluing
import ImpDichotomy.CSP.ScopedTreePaths

/-!
# Paths realize assignments at two actual copied variables

The path follows the unique branches through the least common constraint.
One-consistency fills all other branches without changing the two selected
child assignments. Consequently cycle consistency makes the original
same-parent binary tree relation reflexive, as used in Zhuk Corollary
8.26.1. This conclusion concerns actual tree solutions.
-/

namespace ImpDichotomy.CSP.ScopedInstance.PropagationTree

variable {X D : Type} [DecidableEq D] {P : ScopedInstance X D}

theorem exists_assignment_path (hs : P.IsOneConsistent) {x : X}
    (T : PropagationTree P x) (u v : T.Variables) :
    ∃ p : TreePath P (T.parent u) (T.parent v),
      ∀ a b, p.Supports a b → ∃ φ : T.Variables → D,
        T.IsSolution P.domains φ ∧ φ u = a ∧ φ v = b := by
  classical
  induction T with
  | leaf x =>
      cases u
      cases v
      refine ⟨.nil x, ?_⟩
      intro a b hab
      exact ⟨fun _ => a, hab.2, rfl, hab.1⟩
  | node c hc root children ih =>
      obtain ⟨j, u⟩ := u
      obtain ⟨l, v⟩ := v
      by_cases hjl : j = l
      · subst l
        obtain ⟨p, hp⟩ := ih j u v
        refine ⟨p, ?_⟩
        intro a b hab
        obtain ⟨φj, hφj, hju, hjv⟩ := hp a b hab
        obtain ⟨φ, hφ, hext⟩ := extend_child_solution hs c hc root children j φj hφj
        exact ⟨φ, hφ, (hext u).trans hju, (hext v).trans hjv⟩
      · have hjpath : ∃ p : TreePath P j.val ((children j).parent u),
            ∀ a b, p.Supports a b → ∃ φ : (children j).Variables → D,
              (children j).IsSolution P.domains φ ∧
                φ (children j).rootVariable = a ∧ φ u = b := by
          have h := ih j (children j).rootVariable u
          rw [(children j).parent_rootVariable] at h
          exact h
        have hlpath : ∃ p : TreePath P l.val ((children l).parent v),
            ∀ a b, p.Supports a b → ∃ φ : (children l).Variables → D,
              (children l).IsSolution P.domains φ ∧
                φ (children l).rootVariable = a ∧ φ v = b := by
          have h := ih l (children l).rootVariable v
          rw [(children l).parent_rootVariable] at h
          exact h
        obtain ⟨pj, hpj⟩ := hjpath
        obtain ⟨pl, hpl⟩ := hlpath
        refine ⟨pj.reverse.append (.cons c hc j l pl), ?_⟩
        intro a b hab
        obtain ⟨d, had, hdb⟩ := (TreePath.supports_append_iff pj.reverse _ a b).mp hab
        obtain ⟨e, hde, heb⟩ := hdb
        obtain ⟨φj, hφj, hjroot, hju⟩ := hpj d a ((pj.supports_reverse_iff d a).mp had)
        obtain ⟨φl, hφl, hlroot, hlv⟩ := hpl e b heb
        obtain ⟨z, hz, hzdom, hzj, hzl⟩ :=
          (ScopedConstraint.mem_binaryProjection _ _ _ _ _ _).mp hde
        obtain ⟨φ, hφ, hextj, hextl⟩ := extend_two_child_solutions hs c hc root children j l hjl
          z hz hzdom φj hφj φl hφl (hjroot.trans hzj.symm) (hlroot.trans hzl.symm)
        exact ⟨φ, hφ, (hextj u).trans hju, (hextl v).trans hlv⟩

end ImpDichotomy.CSP.ScopedInstance.PropagationTree

namespace ImpDichotomy.CSP.ScopedInstance

variable {n : ℕ} {D : Type} [DecidableEq D] {P : ScopedInstance (Fin n) D}

theorem IsCycleConsistent.treePath_reflexive_of_eq (hcycle : P.IsCycleConsistent)
    {x y : Fin n} (hx : x ∈ P.vars) (hxy : x = y) (p : TreePath P x y)
    (a : D) (ha : a ∈ P.domains x) : p.Supports a a := by
  subst y
  exact hcycle.treePath_reflexive hx p a ha

theorem PropagationTree.exists_assignment_equal_parents
    (hcycle : P.IsCycleConsistent) {x : Fin n} (T : PropagationTree P x) (hx : x ∈ P.vars)
    (u v : T.Variables) (hparent : T.parent u = T.parent v)
    (a : D) (ha : a ∈ P.domains (T.parent u)) :
    ∃ φ : T.Variables → D, T.IsSolution P.domains φ ∧ φ u = a ∧ φ v = a := by
  obtain ⟨p, hp⟩ := T.exists_assignment_path hcycle.oneConsistent u v
  exact hp a a (hcycle.treePath_reflexive_of_eq (T.parent_mem_vars hx u) hparent p a ha)

end ImpDichotomy.CSP.ScopedInstance
