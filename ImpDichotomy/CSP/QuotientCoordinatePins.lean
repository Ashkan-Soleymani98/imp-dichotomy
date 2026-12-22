import ImpDichotomy.CSP.HeterogeneousAffineCatalogue
import ImpDichotomy.CSP.SolveNonlinkedPinned

/-!
# Actual finite unary domains for selected flattened quotient coordinates

Each domain is filtered from its original finite carrier using the
actual local prime-product chart. Global coordinate numbers come from
the existing heterogeneous flattening. Values outside the selected set
are ignored. The exact conjunction of these unary domains is the selected
flattened-coordinate condition, with no product-projection premise.
-/

namespace ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins

open Algebra ScopedInstance Heterogeneous

variable {X D : Type} [Fintype X] [DecidableEq D] {r : ℕ} {w : (Fin r→D)→D}
    (B : ClosedDomains (X := X) w) {Q : X→Type} {v : ∀ x,(Fin r→Q x)→Q x}
    (W : ∀ x,LinearWitness (v x)) (q : ∀ x,OperationHom (B.operation x) (v x))
    (selected : Finset (Fin (Fintype.card (Coordinate W))))
    (t : ∀ j,ZMod (prime W j))

def MatchesAt (x : X) (a : (B.domains x : Set D)) : Prop :=
  ∀ j : Fin (W x).dimension,coordinateEquiv W ⟨x,j⟩∈selected →
    (W x).equiv (q x a) j=(W x).equiv ((flatten W).symm t x) j

noncomputable def domains (x : X) : Finset D := by
  classical
  exact ((B.domains x).attach.filter (MatchesAt B W q selected t x)).image Subtype.val

theorem domains_subset (x : X) : domains B W q selected t x⊆B.domains x := by
  classical
  intro a ha
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
  exact b.property

theorem mem_domains_iff (x : X) (a : (B.domains x : Set D)) :
    a.val∈domains B W q selected t x ↔ MatchesAt B W q selected t x a := by
  classical
  constructor
  · intro ha
    obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp ha
    have heq : b=a := Subtype.ext hba
    subst b
    exact (Finset.mem_filter.mp hb).2
  · intro ha
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_attach _ a,ha⟩,rfl⟩

theorem domains_nonempty (hq : ∀ x,Function.Surjective (q x)) (x : X) :
    (domains B W q selected t x).Nonempty := by
  obtain ⟨a,ha⟩ := hq x ((flatten W).symm t x)
  refine ⟨a.val,(mem_domains_iff B W q selected t x a).mpr ?_⟩
  intro j _
  rw [ha]

omit [DecidableEq D] in
theorem matches_iff_flatten (a : ∀ x,(B.domains x : Set D)) :
    (∀ x,MatchesAt B W q selected t x (a x)) ↔
      ∀ j∈selected,flatten W (fun x => q x (a x)) j=t j := by
  constructor
  · intro h j hj
    let z := (coordinateEquiv W).symm j
    have hz : (⟨z.1,z.2⟩ : Coordinate W)=z := Sigma.eta z
    have hcoord : coordinateEquiv W ⟨z.1,z.2⟩=j := by
      rw [hz]
      exact (coordinateEquiv W).apply_symm_apply j
    have hlocal := h z.1 z.2 (hcoord.symm ▸ hj)
    have ht := congrFun ((flatten W).apply_symm_apply t) j
    exact (show flatten W (fun x => q x (a x)) j=flatten W ((flatten W).symm t) j from hlocal).trans ht
  · intro h x j hj
    let z := coordinateEquiv W ⟨x,j⟩
    have hvalue := (h z hj).trans (congrFun ((flatten W).apply_symm_apply t) z).symm
    let F := fun z : Coordinate W => (W z.1).equiv (q z.1 (a z.1)) z.2=
      (W z.1).equiv ((flatten W).symm t z.1) z.2
    have hlocal : F ((coordinateEquiv W).symm z) := hvalue
    exact (congrArg F ((coordinateEquiv W).symm_apply_apply (⟨x,j⟩ : Coordinate W))).mp hlocal

theorem respects_domains_iff_flatten (a : ∀ x,(B.domains x : Set D)) :
    (∀ x,(a x).val∈domains B W q selected t x) ↔
      ∀ j∈selected,flatten W (fun x => q x (a x)) j=t j := by
  rw [←matches_iff_flatten B W q selected t a]
  exact forall_congr' (fun x => mem_domains_iff B W q selected t x (a x))

end ImpDichotomy.CSP.HeterogeneousAffine.CoordinatePins
