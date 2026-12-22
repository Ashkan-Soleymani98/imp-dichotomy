import ImpDichotomy.CSP.NativeScopedFragmentation

/-! # Actual finite linked-component domains with subdirect solutions

The new domains are the literal underlying values of the chosen native
component. Solutions in that component give scoped solutions in precisely
these finite domains. Consequently the smaller instance is actually
cycle-consistent and irreducible; neither property is an added premise.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {B : X → Finset D} {m : ℕ}

noncomputable def System.activeLinkedFiniteDomains
    (P : System X (fun x => (B x : Set D)) m) (x : X) (c : (B x : Set D)) : X → Finset D := by
  classical
  exact fun y => ((P.activeLinkedDomain x c y).image Subtype.val).toFinset

theorem System.activeLinkedFiniteDomains_subset
    (P : System X (fun x => (B x : Set D)) m) (x : X) (c : (B x : Set D)) (y : X) :
    P.activeLinkedFiniteDomains x c y ⊆ B y := by
  classical
  intro a ha
  obtain ⟨b, _, rfl⟩ := Set.mem_toFinset.mp ha
  exact b.property

theorem System.mem_activeLinkedFiniteDomains_iff
    (P : System X (fun x => (B x : Set D)) m) (x : X) (c : (B x : Set D))
    (y : X) (a : (B y : Set D)) :
    a.val ∈ P.activeLinkedFiniteDomains x c y ↔ a ∈ P.activeLinkedDomain x c y := by
  classical
  constructor
  · intro h
    obtain ⟨b, hb, hab⟩ := Set.mem_toFinset.mp h
    exact (Subtype.ext hab : b = a) ▸ hb
  · intro h
    exact Set.mem_toFinset.mpr ⟨a, h, rfl⟩

theorem System.activeLinkedFiniteDomains_proper_of_unlinked_pair
    (P : System X (fun x => (B x : Set D)) m) {x : X} (hx : P.Occurs x)
    {a b : (B x : Set D)} (hab : (a, b) ∉ P.LinkedPairs x x) (c : (B x : Set D)) :
    P.activeLinkedFiniteDomains x c x ≠ B x := by
  intro heq
  apply P.activeLinkedDomain_proper_of_unlinked_pair hx hab c
  apply Set.eq_univ_of_forall
  intro d
  apply (P.mem_activeLinkedFiniteDomains_iff x c x d).mp
  exact heq.symm ▸ d.property

theorem System.activeLinkedFiniteDomains_subdirect
    (P : System X (fun x => (B x : Set D)) m)
    (hP : IsSubdirectRelation P.Solutions)
    (hpaths : ∀ {y z}, P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : X} (hx : P.Occurs x) (c : (B x : Set D)) :
    (P.toScoped.withDomains (P.activeLinkedFiniteDomains x c)).HasSubdirectSolutions := by
  have hsub := P.activeLinkedDomain_subdirect_solutions hP hpaths hx c
  intro y a ha
  let a' : (B y.val : Set D) := ⟨a, P.activeLinkedFiniteDomains_subset x c y.val ha⟩
  have haC : a' ∈ P.activeLinkedDomain x c y.val :=
    (P.mem_activeLinkedFiniteDomains_iff x c y.val a').mp ha
  obtain ⟨φ, hφ, hφy⟩ := hsub y.val ⟨a', haC⟩
  let ψ : ∀ z, (B z : Set D) := fun z => (φ z).val
  have hψ : ψ ∈ P.Solutions := hφ
  have hscoped := (P.toScoped_solution_iff ψ).mpr hψ
  refine ⟨P.toScopedAssignment ψ, ⟨?_, hscoped.2⟩, ?_⟩
  · intro z
    exact (P.mem_activeLinkedFiniteDomains_iff x c z.val (ψ z.val)).mpr (φ z.val).property
  · exact congrArg (fun u : P.activeLinkedDomain x c y.val => u.val.val) hφy

theorem System.IsCrucial.activeLinkedFiniteDomains_subdirect
    (P : System X (fun x => (B x : Set D)) m)
    [∀ j, DecidableEq (P.constraint j).Index]
    {r : ℕ} {w : ∀ x, (Fin r → (B x : Set D)) → (B x : Set D)}
    {E : ∀ x, Set (B x : Set D)} (hcr : P.IsCrucial w E)
    (hirr : P.toScoped.IsIrreducible) (hnl : ¬P.IsLinked)
    {x : X} (hx : P.Occurs x) (c : (B x : Set D)) :
    (P.toScoped.withDomains (P.activeLinkedFiniteDomains x c)).HasSubdirectSolutions :=
  P.activeLinkedFiniteDomains_subdirect (hcr.subdirect_solutions_of_irreducible_not_linked P hirr hnl)
    (fun hy hz => hcr.path_between_occurring hy hz) hx c

end ImpDichotomy.CSP.Heterogeneous

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {n m r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {B : Fin n → Finset D}

theorem System.IsCrucial.activeLinkedFiniteDomains_cycle_irreducible
    (P : System (Fin n) (fun x => (B x : Set D)) m)
    [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin r → (B x : Set D)) → (B x : Set D)}
    {E : ∀ x, Set (B x : Set D)} (hcr : P.IsCrucial w E)
    (hirr : P.toScoped.IsIrreducible) (hnl : ¬P.IsLinked)
    {x : Fin n} (hx : P.Occurs x) (c : (B x : Set D)) :
    (P.toScoped.withDomains (P.activeLinkedFiniteDomains x c)).IsCycleConsistent ∧
      (P.toScoped.withDomains (P.activeLinkedFiniteDomains x c)).IsIrreducible := by
  have hsub := hcr.activeLinkedFiniteDomains_subdirect P hirr hnl hx c
  exact ⟨hsub.cycleConsistent, hsub.irreducible⟩

end ImpDichotomy.CSP.Heterogeneous
