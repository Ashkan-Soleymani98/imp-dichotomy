import ImpDichotomy.CSP.LinearClassPresentation
import ImpDichotomy.CSP.FiniteRelativeDomains
import ImpDichotomy.CSP.MinimalDomainProfiles

/-! # The actual minimal linear reduction through a displayed assignment

Every declared variable is restricted to its actual linear-kernel class.
Other ambient names retain their old domains. Minimality follows from
kernel saturation, and an actual proper kernel gives strict domain-profile
descent. These are the linear-class construction leaves in source 9.8;
one-consistency and satisfiability are not inferred from the construction.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

theorem linearKernel_ne_top_of_proper_linear_congruence {E : Type} {r : ℕ}
    {v : (Fin r → E) → E} (c : OperationCongruence v) (hc : c≠⊤)
    (hlinear : IsLinear c.quotientOperation) : linearKernel v≠⊤ := by
  intro htop
  apply hc
  apply (OperationCongruence.eq_top_iff c).mpr
  intro a b
  apply linearKernel_le c hlinear a b
  exact (OperationCongruence.eq_top_iff _).mp htop a b

theorem linearKernel_class_isMinimal {E : Type} [Finite E] {r : ℕ}
    {v : (Fin r → E) → E} (hid : IsIdempotent v) (hr : 2≤r) (a : E) :
    IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse v)
      {b | (linearKernel v).setoid.r a b} := by
  letI : Nonempty E := ⟨a⟩
  let c := linearKernel v
  refine ⟨⟨a,c.setoid.refl a⟩,
    linear_class_isLinearSubuniverse hid c (linearKernel_quotient_isLinear hr) a, ?_⟩
  intro C hne hsub hC
  apply Set.Subset.antisymm hsub
  obtain ⟨b,hb⟩ := hne
  intro d hd
  exact hC.2 b hb d (c.setoid.trans (c.setoid.symm (hsub hb)) hd)

end ImpDichotomy.CSP.AlgebraicReductions

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

noncomputable def linearClassFamily (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) (α : P.vars → D)
    (hα : ∀ x : P.vars, α x∈A.domains x.val) : ∀ x, Set (A.domains x : Set D) := by
  classical
  exact fun x => if hx : x∈P.vars then
    {b | (linearKernel (A.operation x)).setoid.r ⟨α ⟨x,hx⟩,hα _⟩ b} else Set.univ

theorem linearClassFamily_closed (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) (α : P.vars → D)
    (hα : ∀ x : P.vars, α x∈A.domains x.val) (hid : IsIdempotent w) :
    ∀ x, IsSubuniverse (A.operation x) (P.linearClassFamily A α hα x) := by
  classical
  intro x
  by_cases hx : x∈P.vars
  · simp only [linearClassFamily, dif_pos hx]
    exact congruence_class_closed (restrictedOperation_idempotent (A.closed x) hid) _ _
  · simp only [linearClassFamily, dif_neg hx]
    exact isSubuniverse_univ _

noncomputable def linearClassReduction (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) (α : P.vars → D)
    (hα : ∀ x : P.vars, α x∈A.domains x.val) (hid : IsIdempotent w) : ClosedDomains (X := X) w :=
  A.ofRelativeFamily (P.linearClassFamily A α hα) (P.linearClassFamily_closed A α hα hid)

theorem linearClassReduction_relative (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) (α : P.vars → D)
    (hα : ∀ x : P.vars, α x∈A.domains x.val) (hid : IsIdempotent w) (x : P.vars) :
    A.relative (P.linearClassReduction A α hα hid) x.val =
      {b : (A.domains x.val : Set D) | (linearKernel (A.operation x.val)).setoid.r ⟨α x,hα x⟩ b} := by
  rw [linearClassReduction, A.relative_ofRelativeFamily]
  simp only [linearClassFamily, dif_pos x.property]

theorem linearClassReduction_subset (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) (α : P.vars → D)
    (hα : ∀ x : P.vars, α x∈A.domains x.val) (hid : IsIdempotent w) :
    A.subset (P.linearClassReduction A α hα hid) :=
  A.ofRelativeFamily_subset _ _

theorem linearClassReduction_domains_of_not_mem (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) (α : P.vars → D)
    (hα : ∀ x : P.vars, α x∈A.domains x.val) (hid : IsIdempotent w)
    (x : X) (hx : x∉P.vars) :
    (P.linearClassReduction A α hα hid).domains x=A.domains x := by
  classical
  apply Finset.Subset.antisymm (P.linearClassReduction_subset A α hα hid x)
  intro a ha
  let a' : (A.domains x : Set D) := ⟨a,ha⟩
  have hrel : a'∈A.relative (P.linearClassReduction A α hα hid) x := by
    rw [linearClassReduction,A.relative_ofRelativeFamily]
    simp only [linearClassFamily,dif_neg hx]
    exact Set.mem_univ _
  exact hrel

theorem linearClassReduction_contains (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) (α : P.vars → D)
    (hα : ∀ x : P.vars, α x∈A.domains x.val) (hid : IsIdempotent w) (x : P.vars) :
    α x∈(P.linearClassReduction A α hα hid).domains x.val := by
  change (⟨α x,hα x⟩ : (A.domains x.val : Set D))∈A.relative (P.linearClassReduction A α hα hid) x.val
  rw [P.linearClassReduction_relative A α hα hid x]
  exact (linearKernel (A.operation x.val)).setoid.refl _

theorem linearClassReduction_nonempty (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) (α : P.vars → D)
    (hα : ∀ x : P.vars, α x∈A.domains x.val) (hid : IsIdempotent w) :
    ∀ x∈P.vars, ((P.linearClassReduction A α hα hid).domains x).Nonempty := by
  intro x hx
  exact ⟨α ⟨x,hx⟩,P.linearClassReduction_contains A α hα hid ⟨x,hx⟩⟩

theorem linearClassReduction_minimal (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) (α : P.vars → D)
    (hα : ∀ x : P.vars, α x∈A.domains x.val) (hid : IsIdempotent w) (hr : 2≤r)
    (hno : ∀ x∈P.vars, NoProperBinaryAbsorber (A.operation x))
    (hnc : ∀ x∈P.vars, NoProperCenter (A.operation x)) :
    IsMinimalReductionOfType P .linear A (P.linearClassReduction A α hα hid) := by
  have hmin (x : X) (hx : x∈P.vars) :
      IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (A.operation x))
        (A.relative (P.linearClassReduction A α hα hid) x) := by
    rw [P.linearClassReduction_relative A α hα hid ⟨x,hx⟩]
    exact linearKernel_class_isMinimal (restrictedOperation_idempotent (A.closed x) hid) hr _
  exact ⟨⟨P.linearClassReduction_subset A α hα hid,
    fun x hx => ⟨hno x hx,hnc x hx,(hmin x hx).2.1⟩⟩,hmin⟩

theorem linearClassReduction_proper (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) (α : P.vars → D)
    (hα : ∀ x : P.vars, α x∈A.domains x.val) (hid : IsIdempotent w)
    (hproper : ∃ x∈P.vars, linearKernel (A.operation x)≠⊤) :
    IsProperReduction P A (P.linearClassReduction A α hα hid) := by
  obtain ⟨x,hx,hkernel⟩ := hproper
  refine ⟨x,hx,?_⟩
  intro heq
  apply hkernel
  apply (OperationCongruence.eq_top_iff _).mpr
  intro b c
  let a : (A.domains x : Set D) := ⟨α ⟨x,hx⟩,hα _⟩
  have hfull (d : (A.domains x : Set D)) : (linearKernel (A.operation x)).setoid.r a d := by
    have hd : d∈A.relative (P.linearClassReduction A α hα hid) x := by
      change d.val∈(P.linearClassReduction A α hα hid).domains x
      rw [heq]
      exact d.property
    rw [P.linearClassReduction_relative A α hα hid ⟨x,hx⟩] at hd
    exact hd
  exact (linearKernel (A.operation x)).setoid.trans
    ((linearKernel (A.operation x)).setoid.symm (hfull b)) (hfull c)

theorem linearClassReduction_rank_lt (P : ScopedInstance X D)
    (A : ClosedDomains (X := X) w) (α : P.vars → D)
    (hα : ∀ x : P.vars, α x∈A.domains x.val) (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hno : ∀ x∈P.vars, NoProperBinaryAbsorber (A.operation x))
    (hnc : ∀ x∈P.vars, NoProperCenter (A.operation x))
    (hproper : ∃ x∈P.vars, linearKernel (A.operation x)≠⊤) :
    DomainProfile.domainRank P.vars (P.linearClassReduction A α hα hw.1.1).domains <
      DomainProfile.domainRank P.vars A.domains :=
  (P.linearClassReduction_minimal A α hα hw.1.1 hr hno hnc).domainRank_lt
    (P.linearClassReduction_proper A α hα hw.1.1 hproper) hw hr

end ImpDichotomy.CSP.ScopedInstance
