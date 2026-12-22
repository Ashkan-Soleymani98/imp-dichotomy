import ImpDichotomy.CSP.MinimalLinearClassReduction

/-!
# Full linear refinement below an earlier linear-capable domain family

Intermediate domains may be arbitrary subalgebras and need not be
minimal linear subuniverses. A subsequent actual minimal linear class
maps into one class of every ancestor linear kernel. If every nontrivial
ancestor has a proper linear kernel, this strictly lowers the maximum
domain cardinality, even with arbitrarily many copied variable names.

This is an algebraic rank theorem. It does not assert that this extra
linear restriction is an allowed strategy step in a domain with a center,
or that it preserves cycle consistency or nonlinear one-consistency.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

theorem minimal_linear_elements_kernel {E : Type} [Finite E] {r : ℕ}
    {v : (Fin r → E) → E} (hid : IsIdempotent v) (hr : 2≤r)
    {C : Set E} (hC : IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse v) C)
    {a b : E} (ha : a∈C) (hb : b∈C) : (linearKernel v).setoid.r a b := by
  obtain ⟨c,hc,heq⟩ := minimal_nonempty_linear_is_kernel_class hid hr hC
  have hca : (linearKernel v).setoid.r c a := by simpa only [heq,Set.mem_setOf_eq] using ha
  have hcb : (linearKernel v).setoid.r c b := by simpa only [heq,Set.mem_setOf_eq] using hb
  exact (linearKernel v).setoid.trans ((linearKernel v).setoid.symm hca) hcb

end ImpDichotomy.CSP.AlgebraicReductions

namespace ImpDichotomy.CSP.DomainProfile

open scoped BigOperators

variable {D X Y : Type} [Fintype D] [DecidableEq D] [DecidableEq X] [DecidableEq Y]

theorem domainRank_lt_of_all_smaller_than_one
    (vars : Finset X) (A : X → Finset D) (copies : Finset Y) (C : Y → Finset D)
    (x : X) (hx : x∈vars) (hsmall : ∀ y∈copies,(C y).card<(A x).card) :
    domainRank copies C<domainRank vars A := by
  apply (small_weight_sum_lt (family copies C) (A x).card ?_).trans_le
  · change base (D := D)^(A x).card≤∑ S∈family vars A,base (D := D)^S.card
    exact Finset.single_le_sum (f := fun S : Finset D => base (D := D)^S.card)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  · intro S hS
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hS
    exact hsmall y hy

theorem domainRank_lt_of_proper_nontrivial_ancestors
    (vars : Finset X) (A : X → Finset D) (copies : Finset Y) (C : Y → Finset D)
    (parent : Y → X) (hparent : ∀ y∈copies,parent y∈vars)
    (hsub : ∀ y∈copies,C y⊆A (parent y))
    (hproper : ∀ y∈copies,1<(A (parent y)).card → C y≠A (parent y))
    (hnontrivial : ∃ x∈vars,1<(A x).card) :
    domainRank copies C<domainRank vars A := by
  obtain ⟨z,hz,hzcard⟩ := hnontrivial
  obtain ⟨x,hx,hmax⟩ := vars.exists_max_image (fun x => (A x).card) ⟨z,hz⟩
  have hxcard : 1<(A x).card := hzcard.trans_le (hmax z hz)
  apply domainRank_lt_of_all_smaller_than_one vars A copies C x hx
  intro y hy
  by_cases hcard : 1<(A (parent y)).card
  · exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub y hy,hproper y hy hcard⟩)).trans_le (hmax (parent y) (hparent y hy))
  · exact (Finset.card_le_card (hsub y hy)).trans_lt (by omega)

end ImpDichotomy.CSP.DomainProfile

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {D X Y : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D}

theorem ClosedDomains.minimal_linear_proper_in_ancestor
    (A : ClosedDomains (X := X) w) (B C : ClosedDomains (X := Y) w)
    (x : X) (y : Y) (hB : B.domains y⊆A.domains x) (hC : C.domains y⊆B.domains y)
    (hid : IsIdempotent w) (hr : 2≤r)
    (hmin : IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (B.operation y)) (B.relative C y))
    (hproper : linearKernel (A.operation x)≠⊤) : C.domains y≠A.domains x := by
  intro heq
  let f : OperationHom (B.operation y) (A.operation x) := {
    toFun := fun a => ⟨a.val,hB a.property⟩
    map_operation := fun _ => Subtype.ext rfl
  }
  apply hproper
  apply (OperationCongruence.eq_top_iff _).mpr
  intro a b
  have haC : a.val∈C.domains y := heq.symm ▸ a.property
  have hbC : b.val∈C.domains y := heq.symm ▸ b.property
  let aB : (B.domains y : Set D) := ⟨a.val,hC haC⟩
  let bB : (B.domains y : Set D) := ⟨b.val,hC hbC⟩
  have hab := minimal_linear_elements_kernel (restrictedOperation_idempotent (B.closed y) hid)
    hr hmin (a := aB) (b := bB) haC hbC
  exact f.map_linearKernel hr aB bB hab

theorem ClosedDomains.full_linear_refinement_rank_lt_ancestor
    [DecidableEq X] [DecidableEq Y]
    (vars : Finset X) (A : ClosedDomains (X := X) w)
    (copies : Finset Y) (B C : ClosedDomains (X := Y) w) (parent : Y → X)
    (hparent : ∀ y∈copies,parent y∈vars)
    (hB : ∀ y∈copies,B.domains y⊆A.domains (parent y))
    (hC : ∀ y∈copies,C.domains y⊆B.domains y)
    (hid : IsIdempotent w) (hr : 2≤r)
    (hmin : ∀ y∈copies,IsMinimalNonemptySubuniverseOf
      (IsLinearSubuniverse (B.operation y)) (B.relative C y))
    (hproper : ∀ x∈vars,1<(A.domains x).card → linearKernel (A.operation x)≠⊤)
    (hnontrivial : ∃ x∈vars,1<(A.domains x).card) :
    DomainProfile.domainRank copies C.domains<DomainProfile.domainRank vars A.domains := by
  apply DomainProfile.domainRank_lt_of_proper_nontrivial_ancestors vars A.domains copies C.domains parent hparent
    (fun y hy => (hC y hy).trans (hB y hy)) ?_ hnontrivial
  intro y hy hycard
  exact A.minimal_linear_proper_in_ancestor B C (parent y) y (hB y hy) (hC y hy) hid hr
    (hmin y hy) (hproper (parent y) (hparent y hy) hycard)

end ImpDichotomy.CSP.ScopedInstance
