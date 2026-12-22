import ImpDichotomy.CSP.ScopedCoding

/-!
# Linked congruences and maximal extensions for actual scoped instances

The computed finite-language coding preserves all constraint-path endpoint
relations. Cycle consistency therefore gives the actual linked congruence on
each current domain. Every nonlinked scoped instance has an occurring variable
where this congruence is proper, hence is contained in a maximal proper
congruence by finite maximal extension.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra

variable {n : ℕ} {D : Type} [DecidableEq D]

theorem coded_pathSupports_valueConnected (P : ScopedInstance (Fin n) D)
    {x y : P.vars} (path : ConstraintPath P.codedInstance x y) {a b : D}
    (h : path.Supports P.codedDomains a b) : P.ValueConnected (x.val, a) (y.val, b) := by
  induction path generalizing a with
  | nil x =>
      rcases h with ⟨rfl, _⟩
      exact .refl
  | cons link rest ih =>
      obtain ⟨c, hac, hcb⟩ := h
      exact (Relation.ReflTransGen.single ((P.coded_valueStep_iff _ _ _ _).mpr ⟨link, hac⟩)).trans (ih hcb)

theorem coded_valueConnected_iff (P : ScopedInstance (Fin n) D)
    (x y : P.vars) (a b : D) (ha : a ∈ P.domains x.val) :
    P.ValueConnected (x.val, a) (y.val, b) ↔
      ∃ path : ConstraintPath P.codedInstance x y, path.Supports P.codedDomains a b := by
  constructor
  · intro h
    have build {u v : Fin n × D} (h : P.ValueConnected u v)
        (hu : u.1 ∈ P.vars) (ha : u.2 ∈ P.domains u.1) :
        ∃ hv : v.1 ∈ P.vars, ∃ path : ConstraintPath P.codedInstance ⟨u.1, hu⟩ ⟨v.1, hv⟩,
          path.Supports P.codedDomains u.2 v.2 := by
      induction h with
      | refl => exact ⟨hu, .nil _, rfl, ha⟩
      | @tail v w huv hvw ih =>
          obtain ⟨hv, path, hpath⟩ := ih
          have hw := (P.valueStep_endpoints hvw).2
          obtain ⟨link, hlink⟩ := (P.coded_valueStep_iff ⟨v.1, hv⟩ ⟨w.1, hw⟩ _ _).mp hvw
          exact ⟨hw, path.append (.cons link (.nil _)),
            hpath.append ⟨_, hlink, rfl, hlink.endpoints.2⟩⟩
    obtain ⟨hy, path, hpath⟩ := build h x.property ha
    exact ⟨path, hpath⟩
  · rintro ⟨path, hpath⟩
    exact P.coded_pathSupports_valueConnected path hpath

def IsCycleConsistent (P : ScopedInstance (Fin n) D) : Prop :=
  CSP.IsCycleConsistent P.codedInstance P.codedDomains

theorem coded_oneConsistent_iff (P : ScopedInstance (Fin n) D) :
    CSP.IsOneConsistent P.codedInstance P.codedDomains ↔ P.IsOneConsistent := by
  constructor
  · intro h c hc q a ha
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    let j := Algorithm.finiteScopeIndex (P.constraints.get i).scope q
    have ha' : a ∈ P.codedDomains ((P.codedConstraint i).scope j) := by
      simpa [codedDomains, codedConstraint, j] using ha
    obtain ⟨u, hu, hadm, huj⟩ := h (P.codedConstraint i) (List.mem_ofFn.mpr ⟨i, rfl⟩) j a ha'
    refine ⟨(fun x => u (Algorithm.finiteScopeIndex (P.constraints.get i).scope x)),
      (P.mem_codedLanguage_table i u).mp hu, ?_, huj⟩
    intro x
    have hdom := hadm.1 (Algorithm.finiteScopeIndex (P.constraints.get i).scope x)
    simpa [codedDomains, codedConstraint] using hdom
  · intro h c hc j a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    let q := (Algorithm.finiteScopeIndex (P.constraints.get i).scope).symm j
    obtain ⟨z, hz, hadm, hzq⟩ := h _ (List.get_mem _ i) q a ha
    let u : Fin (P.codedLanguage.arity i) → D :=
      fun r => z ((Algorithm.finiteScopeIndex (P.constraints.get i).scope).symm r)
    refine ⟨u, Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_, hzq⟩
    constructor
    · intro r
      exact hadm _
    · intro r s hrs
      have hval := congrArg (fun v : P.vars => v.val) hrs
      exact congrArg z (Subtype.ext hval)

theorem IsCycleConsistent.oneConsistent {P : ScopedInstance (Fin n) D} (h : P.IsCycleConsistent) :
    P.IsOneConsistent := (P.coded_oneConsistent_iff).mp h.1

def linkedOperationCongruence {k : ℕ} {w : (Fin k → D) → D}
    (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin k → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table)
    (hcycle : P.IsCycleConsistent) (x : P.vars) :
    OperationCongruence (restrictedOperation (hclosed x.val)) :=
  linkedCongruence (P := P.codedInstance) (domains := P.codedDomains)
    (P.codedLanguage_preserves htables) (fun y : P.vars => hclosed y.val) hcycle x

theorem linkedOperationCongruence_rel {k : ℕ} {w : (Fin k → D) → D}
    (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin k → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table)
    (hcycle : P.IsCycleConsistent) (x : P.vars) (a b : P.domains x.val) :
    (P.linkedOperationCongruence hclosed htables hcycle x).setoid.r a b ↔
      P.ValueConnected (x.val, a.val) (x.val, b.val) := by
  change LinkedByPaths P.codedInstance P.codedDomains x a.val b.val ↔ _
  exact (P.coded_valueConnected_iff x x a.val b.val a.property).symm

theorem exists_maximal_congruence_of_not_linked {k : ℕ} {w : (Fin k → D) → D}
    (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin k → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table)
    (hcycle : P.IsCycleConsistent) (hnot : ¬ P.IsLinked) :
    ∃ x : P.vars, P.Occurs x.val ∧
      ∃ c : OperationCongruence (restrictedOperation (hclosed x.val)),
        c.IsMaximalProper ∧ ∀ a b : P.domains x.val,
          P.ValueConnected (x.val, a.val) (x.val, b.val) → c.setoid.r a b := by
  classical
  unfold IsLinked at hnot
  push_neg at hnot
  obtain ⟨x, hx, a, ha, b, hb, hab⟩ := hnot
  have hxP : x ∈ P.vars := by
    obtain ⟨c, hc, hxc⟩ := hx
    exact P.scopes_subset c hc hxc
  let xv : P.vars := ⟨x, hxP⟩
  let linked := P.linkedOperationCongruence hclosed htables hcycle xv
  have hproper : linked ≠ ⊤ := by
    intro htop
    have hrel := (OperationCongruence.eq_top_iff linked).mp htop ⟨a, ha⟩ ⟨b, hb⟩
    exact hab ((P.linkedOperationCongruence_rel hclosed htables hcycle xv _ _).mp hrel)
  obtain ⟨c, hle, hmax⟩ := linked.exists_maximal_proper_extension hproper
  refine ⟨xv, hx, c, hmax, ?_⟩
  intro a b hab
  exact hle a b ((P.linkedOperationCongruence_rel hclosed htables hcycle xv a b).mpr hab)

end ImpDichotomy.CSP.ScopedInstance
