import ImpDichotomy.CSP.TreeAssignments

/-!
# Retargeting an actual constraint tree after a domain change

Only the initial instance domains change. The actual constraint
occurrences, fresh copied variables, parent labels and solution semantics
are preserved by explicit equivalences.
-/

namespace ImpDichotomy.CSP.ScopedInstance.PropagationTree

variable {X D : Type} {P : ScopedInstance X D}

def retargetDomains (domains : Domains X D) : {x : X} →
    PropagationTree P x → PropagationTree (P.withDomains domains) x
  | _, .leaf x => .leaf x
  | _, .node c hc root children =>
      .node (P := P.withDomains domains) c hc root (fun j => (children j).retargetDomains domains)

def retargetEquiv (domains : Domains X D) : {x : X} → (T : PropagationTree P x) →
    T.Variables ≃ (T.retargetDomains domains).Variables
  | _, .leaf _ => Equiv.refl _
  | _, .node c hc root children =>
      { toFun := fun v => ⟨v.1, (children v.1).retargetEquiv domains v.2⟩
        invFun := fun v => ⟨v.1, ((children v.1).retargetEquiv domains).symm v.2⟩
        left_inv := by
          rintro ⟨j, v⟩
          change (⟨j, ((children j).retargetEquiv domains).symm
            ((children j).retargetEquiv domains v)⟩ : (q : c.scope) × (children q).Variables) = ⟨j, v⟩
          rw [Equiv.symm_apply_apply]
        right_inv := by
          rintro ⟨j, v⟩
          change (⟨j, (children j).retargetEquiv domains
            (((children j).retargetEquiv domains).symm v)⟩ :
              (q : c.scope) × ((children q).retargetDomains domains).Variables) = ⟨j, v⟩
          rw [Equiv.apply_symm_apply] }

theorem retargetEquiv_root (domains : Domains X D) {x : X} (T : PropagationTree P x) :
    T.retargetEquiv domains T.rootVariable = (T.retargetDomains domains).rootVariable := by
  induction T with
  | leaf x => rfl
  | node c hc root children ih =>
      change (⟨root, (children root).retargetEquiv domains (children root).rootVariable⟩ :
        (q : c.scope) × ((children q).retargetDomains domains).Variables) =
          ⟨root, ((children root).retargetDomains domains).rootVariable⟩
      rw [ih root]

theorem retargetEquiv_symm_root (domains : Domains X D) {x : X} (T : PropagationTree P x) :
    (T.retargetEquiv domains).symm (T.retargetDomains domains).rootVariable = T.rootVariable := by
  apply (T.retargetEquiv domains).injective
  rw [Equiv.apply_symm_apply, T.retargetEquiv_root domains]

theorem retargetEquiv_parent (domains : Domains X D) {x : X} (T : PropagationTree P x)
    (v : T.Variables) :
    (T.retargetDomains domains).parent (T.retargetEquiv domains v) = T.parent v := by
  induction T with
  | leaf x => rfl
  | node c hc root children ih =>
      obtain ⟨j, v⟩ := v
      exact ih j v

theorem retarget_solution_iff (domains A : Domains X D) {x : X} (T : PropagationTree P x)
    (φ : T.Variables → D) :
    T.IsSolution A φ ↔ (T.retargetDomains domains).IsSolution A
      (fun v => φ ((T.retargetEquiv domains).symm v)) := by
  induction T with
  | leaf x => rfl
  | node c hc root children ih =>
      change ((fun j => φ ⟨j, (children j).rootVariable⟩) ∈ c.table ∧
          ∀ j, (children j).IsSolution A (fun v => φ ⟨j, v⟩)) ↔
        ((fun j => φ ⟨j, ((children j).retargetEquiv domains).symm
            ((children j).retargetDomains domains).rootVariable⟩) ∈ c.table ∧
          ∀ j, ((children j).retargetDomains domains).IsSolution A
            (fun v => φ ⟨j, ((children j).retargetEquiv domains).symm v⟩))
      simp only [retargetEquiv_symm_root]
      apply and_congr Iff.rfl
      constructor
      · intro h j
        exact (ih j (fun v => φ ⟨j, v⟩)).mp (h j)
      · intro h j
        exact (ih j (fun v => φ ⟨j, v⟩)).mpr (h j)

end ImpDichotomy.CSP.ScopedInstance.PropagationTree
