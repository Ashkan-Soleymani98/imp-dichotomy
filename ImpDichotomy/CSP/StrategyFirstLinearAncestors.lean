import ImpDichotomy.CSP.LinearRefinementAncestorRank

/-!
# Actual bounded ancestors before the first nonminimal linear extension

Only the strategy prefix preceding the displayed ancestor must be
minimal. Later linear image completions may be nonminimal and their
profiles may increase. Literal stage inclusions still map an auxiliary
full linear refinement into the ancestor classes, giving the strict rank
bound needed by the repaired central/PC body calls.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X Y D : Type} [Fintype D] [DecidableEq D] [DecidableEq X] [DecidableEq Y]
    {r bound : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance Y D}

theorem domains_subset_earlier_stage (S : ReductionStrategy P w)
    (i j : Fin (S.length+1)) (hij : i≤j) : (S.stages i).subset (S.stages j) := by
  revert i
  induction j using Fin.induction with
  | zero =>
      intro i hi
      have heq : i=0 := Fin.ext (by change i.val=0; have : i.val≤0:=hi; omega)
      subst i
      exact fun _ => Finset.Subset.refl _
  | succ j ih =>
      intro i hij
      by_cases heq : i=j.succ
      · subst i
        exact fun _ => Finset.Subset.refl _
      · have hprev : i≤j.castSucc := by
          have hne : i.val≠j.val+1 := fun h => heq (Fin.ext h)
          change i.val≤j.val
          have hle : i.val≤j.val+1:=hij
          omega
        exact fun x => ((S.step j).1 x).trans (ih i hprev x)

theorem profileRank_le_of_minimal_prefix (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) (k : Fin (S.length+1))
    (hprefix : ∀ i : Fin S.length,i.succ≤k →
      IsMinimalReductionOfType P (S.kinds i) (S.stages i.castSucc) (S.stages i.succ)) :
    S.profileRank k≤S.profileRank 0 := by
  revert hprefix
  induction k using Fin.induction with
  | zero => intro _; exact Nat.le_refl _
  | succ k ih =>
      intro hprefix
      have hprev : S.profileRank k.castSucc≤S.profileRank 0 := ih (fun i hi =>
        hprefix i (hi.trans (by change k.val≤k.val+1; omega)))
      exact ((hprefix k (le_refl _)).domainRank_lt (S.proper k) hw hr).le.trans hprev

theorem full_refinement_rank_lt_minimal_prefix_ancestor (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) (k : Fin (S.length+1))
    (hprefix : ∀ i : Fin S.length,i.succ≤k →
      IsMinimalReductionOfType P (S.kinds i) (S.stages i.castSucc) (S.stages i.succ))
    (hbound : S.profileRank 0≤bound)
    (hproper : ∀ y∈P.vars,1<((S.stages k).domains y).card →
      linearKernel ((S.stages k).operation y)≠⊤)
    (hnontrivial : ∃ y∈P.vars,1<((S.stages k).domains y).card)
    (copies : Finset X) (B C : ClosedDomains (X := X) w) (parent : X → Y)
    (hparent : ∀ x∈copies,parent x∈P.vars)
    (hbody : ∀ x∈copies,B.domains x⊆(S.stages (Fin.last S.length)).domains (parent x))
    (hC : ∀ x∈copies,C.domains x⊆B.domains x)
    (hmin : ∀ x∈copies,IsMinimalNonemptySubuniverseOf
      (IsLinearSubuniverse (B.operation x)) (B.relative C x)) :
    DomainProfile.domainRank copies C.domains<bound := by
  have hancestor : ∀ x∈copies,B.domains x⊆(S.stages k).domains (parent x) := by
    intro x hx
    exact (hbody x hx).trans (S.domains_subset_earlier_stage k (Fin.last S.length) (Fin.le_last _) (parent x))
  exact ((S.stages k).full_linear_refinement_rank_lt_ancestor P.vars copies B C parent
    hparent hancestor hC hw.1.1 hr hmin hproper hnontrivial).trans_le
      ((S.profileRank_le_of_minimal_prefix hw hr k hprefix).trans hbound)

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
