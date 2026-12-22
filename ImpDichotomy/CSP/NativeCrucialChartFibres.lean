import ImpDichotomy.CSP.NativeMaximalCrucialFamilies

/-!
# Recomputed omitted chart fibres and actual native crucial certificates

Onto local quotient maps make every chart fibre nonempty, even when the
chart has no parameters. The chosen omitted parameter is recomputed for
the final active pool. Every all-weaker representative replacement covers
every target chart parameter, not only the omitted one.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeWeakeningPools

open Algebra Relations
open Relations.CoverageDeletion

variable {X Z : Type} {A T : X→Type}

def chartDomains (q : ∀ x,A x→T x) (chart : Z→∀ x,T x) (z : Z) (x : X) : Set (A x) :=
  {a | q x a=chart z x}

def chartFibre (q : ∀ x,A x→T x) (chart : Z→∀ x,T x) (z : Z) : Set (∀ x,A x) :=
  {a | ∀ x,q x (a x)=chart z x}

theorem chartFibre_iff_domains (q : ∀ x,A x→T x) (chart : Z→∀ x,T x) (z : Z) (a : ∀ x,A x) :
    a∈chartFibre q chart z ↔ ∀ x,a x∈chartDomains q chart z x := Iff.rfl

theorem chartFibre_nonempty (q : ∀ x,A x→T x) (hq : ∀ x,Function.Surjective (q x))
    (chart : Z→∀ x,T x) (z : Z) : (chartFibre q chart z).Nonempty := by
  classical
  choose a ha using fun x => hq x (chart z x)
  exact ⟨a,ha⟩

variable {N M L k : ℕ}
    (pool : Fin N → Constraint X A) (available current : Finset (Fin N))
    (P : System X A M) (w : ∀ x,(Fin k→A x)→A x)
    (hsource : ∀ i∈available,∃ j : Fin M,(pool i).WeakerOrEquivalent (P.constraint j))
    (hcomplete : Complete pool P w available)
    (hup : Upward available current (poolLe pool))
    (target : Set Z) (q : ∀ x,A x→T x) (chart : Z→∀ x,T x)
    (hfull : ∀ i,Minimal current (poolLe pool) i →
      Full target (chartFibre q chart) (fun j => (pool j).predicate) (remove current (poolLe pool) i))
    (e : Fin L≃FirstIndices pool current)
    [∀ i,DecidableEq (pool i).Index]

include hsource hcomplete hup hfull in
theorem representativeSystem_chart_crucial
    (hnodummy : ∀ i∈available,NoDummy (pool i).relation)
    (hq : ∀ x,Function.Surjective (q x))
    (hnotfull : ¬Full target (chartFibre q chart) (fun i => (pool i).predicate) current) :
    ∃ z∈target,(representativeSystem pool current e).IsCrucial w (chartDomains q chart z) ∧
      ∀ (selected : Fin L) u,u∈target →
        ∃ a∈(representativeSystem pool current e).solutionsAfterWeakening w selected,
          ∀ x,q x (a x)=chart u x := by
  obtain ⟨z,hz,homit⟩ := omitted_fibre target (chartFibre q chart)
    (fun i => (pool i).predicate) current hnotfull
  refine ⟨z,hz,representativeSystem_isCrucial pool available current P w hsource hcomplete hup
    target (chartFibre q chart) hfull e hnodummy z hz
      (chartFibre_nonempty q hq chart z) (chartDomains q chart z)
      (chartFibre_iff_domains q chart z) homit,?_⟩
  intro selected u hu
  obtain ⟨a,haf,ha⟩ := representativeSystem_allWeaker_coverage pool available current P w
    hsource hcomplete hup target (chartFibre q chart) hfull e selected u hu
  exact ⟨a,ha,haf⟩

include hsource hcomplete hup hfull in
theorem representativeSystem_chart_certificate
    (hnodummy : ∀ i∈available,NoDummy (pool i).relation)
    (hcompat : ∀ i∈available,(pool i).Compatible w)
    (hinj : ∀ i∈available,Function.Injective (pool i).scope)
    (hq : ∀ x,Function.Surjective (q x))
    (hnotfull : ¬Full target (chartFibre q chart) (fun i => (pool i).predicate) current) :
    ∃ z∈target,(representativeSystem pool current e).IsCrucial w (chartDomains q chart z) ∧
      (∀ j,((representativeSystem pool current e).constraint j).Compatible w) ∧
      ExpandedCovering P id (representativeSystem pool current e) ∧
      ∀ (selected : Fin L) u,u∈target →
        ∃ a∈(representativeSystem pool current e).solutionsAfterWeakening w selected,
          ∀ x,q x (a x)=chart u x := by
  obtain ⟨z,hz,hcr,hcoverage⟩ := representativeSystem_chart_crucial pool available current P w
    hsource hcomplete hup target q chart hfull e hnodummy hq hnotfull
  exact ⟨z,hz,hcr,
    representativeSystem_compatible pool current e available hup.1 w hcompat,
    representativeSystem_expanded pool current e P available hup.1 hinj hsource,hcoverage⟩

end ImpDichotomy.CSP.Heterogeneous.NativeWeakeningPools
