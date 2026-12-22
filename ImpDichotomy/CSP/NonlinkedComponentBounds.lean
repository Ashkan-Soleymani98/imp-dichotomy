import ImpDichotomy.CSP.NonlinkedComponentInputs
import ImpDichotomy.CSP.IrreducibilityBounds

/-!
# Strict recursive maximum-domain bounds after linked-component pruning

Every occurring coordinate shrinks in a proper linked component.
Unused coordinates have been removed from the actual recursive input,
so an untouched large unused domain cannot invalidate the strict maximum
bound. The distinct-domain profile decreases as well.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n m : ℕ}
    {B : Fin n→Finset D}

theorem System.nonlinkedComponentInput_maxDomainSize_lt
    (P : System (Fin n) (fun x => (B x : Set D)) m) (hcycle : P.IsPathCycleConsistent)
    (hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : Fin n} (hx : P.Occurs x) {a b : (B x : Set D)}
    (hab : (a,b)∉P.LinkedPairs x x) (c : (B x : Set D)) :
    (P.nonlinkedComponentInput x c).maxDomainSize<P.toScoped.maxDomainSize := by
  have hmax : 0<P.toScoped.maxDomainSize :=
    (Finset.card_pos.mpr ⟨c.val,c.property⟩).trans_le
      (Finset.le_sup (s := P.toScoped.vars) (f := fun y => (B y).card) (Finset.mem_univ x))
  apply (Finset.sup_lt_iff hmax).mpr
  intro y hy
  have hyocc : P.Occurs y := (P.toScoped_occurs_iff y).mp ((P.toScoped.mem_activeVariables y).mp hy)
  obtain ⟨path⟩ := hpaths hx hyocc
  have hproper := P.activeLinkedFiniteDomains_proper_of_reachable hcycle hx hyocc path hab c
  have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨P.activeLinkedFiniteDomains_subset x c y,hproper⟩)
  exact hcard.trans_le (Finset.le_sup (s := P.toScoped.vars) (f := fun z => (B z).card) (Finset.mem_univ y))

theorem System.nonlinkedComponentInput_domainRank_lt
    (P : System (Fin n) (fun x => (B x : Set D)) m) (hcycle : P.IsPathCycleConsistent)
    (hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : Fin n} (hx : P.Occurs x) {a b : (B x : Set D)}
    (hab : (a,b)∉P.LinkedPairs x x) (c : (B x : Set D)) :
    DomainProfile.domainRank (P.nonlinkedComponentInput x c).vars
      (P.nonlinkedComponentInput x c).domains<DomainProfile.domainRank P.toScoped.vars B :=
  P.activeLinkedFiniteDomains_active_rank_lt hcycle hpaths hx hab c

end ImpDichotomy.CSP.Heterogeneous
