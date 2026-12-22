import ImpDichotomy.CSP.ProjectedPrivateRows
import ImpDichotomy.CSP.PCMinimalFormulaProjections
import ImpDichotomy.CSP.CopiedReductions

/-! # The subdirect-original branch of irreducibility preservation

The original-domain projected lift supplies full images only at its
displayed variables. The actual fresh-private formula has no other
repeated names, so the precise PC formula theorem applies. The other
three types use their checked unary minimal projection theorem. The
result concerns the actual reduced projected instance Q.
-/

namespace ImpDichotomy.CSP.ScopedInstance.DomainProjectionSources

open Algebra AlgebraicReductions Relations Heterogeneous

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
  {P Q : ScopedInstance X D} {r : ℕ} {w : (Fin r → D) → D}
  {A B : ClosedDomains (X := X) w}

theorem subdirect_of_minimal_nonPC
    (S : DomainProjectionSources P Q B.domains)
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P kind A B) (hkind : kind≠.pc)
    (hA : A.domains=P.domains) (hvars : Q.vars⊆P.vars)
    (hdom : ∀ x∈Q.vars,Q.domains x=B.domains x)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hP : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hsub : S.originalLift.HasSubdirectSolutions) (hsat : Q.Solutions.Nonempty) :
    Q.HasSubdirectSolutions := by
  classical
  let Ac := A.copy S.privateParent
  let Bc := B.copy S.privateParent
  have hBA : Ac.subset Bc := fun y => hmin.1.1 (S.privateParent y)
  have hne := S.privateRows_restriction_nonempty A.domains hmin.1.1 hdom hsat
  have hclosed := S.privateRows_closed A hP
  have hinside : ∀ f∈S.privateRows A.domains,∀ y,f y∈Ac.domains y := fun _ h => h.2
  intro x b hb
  have hbB : b∈B.domains x.val := hdom x.val x.property ▸ hb
  have honto : ∀ a∈Ac.domains (.inl x),∃ f∈S.privateRows A.domains,f (.inl x)=a :=
    S.privateRows_common_onto A.domains hA hsub x
  have hfull : restrictedCoordinateImage (S.privateRows A.domains)
      (fun y => (Bc.domains y : Set D)) (.inl x) = (Bc.domains (.inl x) : Set D) := by
    cases kind with
    | absorbing =>
      obtain ⟨term,ht⟩ := hmin.2
      exact Ac.minimal_absorbing_coordinateImage Bc hclosed hinside term
        (fun y => (ht _ (S.privateParent_mem_original hvars y)).2.2.2.1)
        hne (.inl x) honto (ht x.val (hvars x.property))
    | central =>
      exact Ac.minimal_center_coordinateImage Bc hBA hw hclosed hinside
        (fun y => (hmin.2 _ (S.privateParent_mem_original hvars y)).2.1)
        hne (.inl x) honto (hmin.2 x.val (hvars x.property))
    | pc => exact (hkind rfl).elim
    | linear =>
      exact Ac.minimal_linear_coordinateImage Bc hBA hr hclosed hinside
        (fun y => (hmin.2 _ (S.privateParent_mem_original hvars y)).2.1)
        hne (.inl x) honto (hmin.1.2 x.val (hvars x.property)).1
        (hmin.2 x.val (hvars x.property))
  have hbImage : b∈restrictedCoordinateImage (S.privateRows A.domains)
      (fun y => (Bc.domains y : Set D)) (.inl x) := hfull.symm ▸ hbB
  obtain ⟨f,hf,hfB,hfx⟩ := hbImage
  exact ⟨fun z => f (.inl z),S.privateRows_restricted_solution A.domains hdom hf hfB,hfx⟩

theorem subdirect_of_minimal_pc
    (S : DomainProjectionSources P Q B.domains)
    (hmin : IsMinimalReductionOfType P .pc A B)
    (hA : A.domains=P.domains) (hvars : Q.vars⊆P.vars)
    (hdom : ∀ x∈Q.vars,Q.domains x=B.domains x)
    (hw : IsSpecialWeakNearUnanimity w) (hone : P.IsOneConsistent)
    (hP : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hsub : S.originalLift.HasSubdirectSolutions) (hsat : Q.Solutions.Nonempty) :
    Q.HasSubdirectSolutions := by
  classical
  let T := S.privateDomainSystem A.domains
  let Ac := A.copy S.privateParent
  let Bc := B.copy S.privateParent
  have hT : T.PreservedBy (fun y => Ac.operation y) :=
    System.restrictDomains_preserved (S.privateRawSystem_preserved hP)
      (fun y => A.closed (S.privateParent y))
  have hspecial : ∀ y,IsSpecialWeakNearUnanimity (Ac.operation y) :=
    fun y => restrictedOperation_isSpecialWeakNearUnanimity (A.closed (S.privateParent y)) hw
  have honeT : T.IsOneConsistentOn (fun _ => Set.univ) := by
    change (S.privateDomainSystem A.domains).IsOneConsistentOn _
    rw [hA]
    exact S.privateDomainSystem_oneConsistent hone
  have hrepeated : ∀ y,T.RepeatedVariable y →
      ∀ b : (A.domains (S.privateParent y) : Set D),∃ a∈T.Solutions,a y=b := by
    change ∀ y,(S.privateDomainSystem A.domains).RepeatedVariable y →
      ∀ b : (A.domains (S.privateParent y) : Set D),∃ a∈(S.privateDomainSystem A.domains).Solutions,a y=b
    rw [hA]
    exact S.privateDomainSystem_repeated_full hsub
  obtain ⟨base,hbase,hbaseB⟩ := S.privateRows_restriction_nonempty A.domains hmin.1.1 hdom hsat
  let g : ∀ y : S.PrivateVariables,(A.domains (S.privateParent y) : Set D) := fun y => ⟨base y,hbase.2 y⟩
  have hg : g∈T.Solutions := hbase.1
  intro x b hb
  have hbB : b∈B.domains x.val := hdom x.val x.property ▸ hb
  have hroot : ∀ b : (A.domains x.val : Set D),∃ a∈T.Solutions,a (.inl x)=b := by
    change ∀ b : (A.domains x.val : Set D),∃ a∈(S.privateDomainSystem A.domains).Solutions,a (.inl x)=b
    rw [hA]
    exact S.privateDomainSystem_common_full hsub x
  have hne : (restrictedCoordinateProjection (fun y => Ac.relative Bc y) T.Solutions (.inl x)).Nonempty :=
    ⟨g (.inl x),g,hg,hbaseB,rfl⟩
  have heq := T.minimal_pc_restricted_projection hT hspecial honeT hrepeated
    (fun y => Ac.relative Bc y)
    (fun y => (hmin.1.2 _ (S.privateParent_mem_original hvars y)).2.2)
    (.inl x) hroot (hmin.1.2 x.val (hvars x.property)).1
    (hmin.1.2 x.val (hvars x.property)).2.1 (hmin.2 x.val (hvars x.property)) hne
  let b' : (A.domains x.val : Set D) := ⟨b,hmin.1.1 x.val hbB⟩
  have hbImage : b'∈restrictedCoordinateProjection (fun y => Ac.relative Bc y) T.Solutions (.inl x) :=
    heq.symm ▸ hbB
  obtain ⟨a,ha,haB,hax⟩ := hbImage
  have hf : (fun y => (a y).val)∈S.privateRows A.domains := ⟨ha,fun y => (a y).property⟩
  exact ⟨fun z => (a (.inl z)).val,
    S.privateRows_restricted_solution A.domains hdom hf haB,congrArg Subtype.val hax⟩

end ImpDichotomy.CSP.ScopedInstance.DomainProjectionSources
