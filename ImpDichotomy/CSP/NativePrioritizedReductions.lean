import ImpDichotomy.CSP.NativeRenamingReadback
import ImpDichotomy.CSP.NextPrioritizedNonlinearOrLinear

/-! # Actual globally prioritized reductions on arbitrary finite native names

Finite numbering supplies the checked finite-scoped next-step theorem.
The selected domains, their actual coherent supports, minimality and
properness are then read back to the literal native variables. A central
candidate retains global absence of binary absorption, and a PC candidate
retains global absence of binary absorption and centers.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m n : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}
    {P : System X (fun x => (A x : Set D)) m}

structure NativePrioritizedNonlinearStep (S : ReductionStrategy P.toScoped w) where
  kind : ReductionKind
  nonlinear : kind≠.linear
  target : ClosedDomains (X := X) w
  minimal : IsMinimalReductionOfType P.toScoped kind (S.stages (Fin.last S.length)) target
  proper : IsProperReduction P.toScoped (S.stages (Fin.last S.length)) target
  oneConsistent : (P.toScoped.withDomains target.domains).IsOneConsistent
  nonempty : (P.toScoped.withDomains target.domains).NonemptyDomains
  central_noBinary : kind=.central → ∀ x∈P.toScoped.vars,
    NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x)
  pc_noBC : kind=.pc → ∀ x∈P.toScoped.vars,
    NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x) ∧
      NoProperCenter ((S.stages (Fin.last S.length)).operation x)

private theorem renamed_noBinary_readback
    (S : ReductionStrategy P.toScoped w) (e : X≃Fin n)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (h : ∀ y∈(P.renameVariables e).toScoped.vars,
      NoProperBinaryAbsorber (((S.nativeRenameStrategy e hinj).stages (Fin.last S.length)).operation y)) :
    ∀ x∈P.toScoped.vars,NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x) := by
  have hback : ∀ x∈P.toScoped.vars,NoProperBinaryAbsorber
      ((((S.nativeRenameStrategy e hinj).stages (Fin.last S.length)).comap e).operation x) :=
    fun x _ => h (e x) (Finset.mem_univ _)
  rw [S.nativeRenameStrategy_stage_comap e hinj] at hback
  exact hback

private theorem renamed_noBC_readback
    (S : ReductionStrategy P.toScoped w) (e : X≃Fin n)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (h : ∀ y∈(P.renameVariables e).toScoped.vars,
      NoProperBinaryAbsorber (((S.nativeRenameStrategy e hinj).stages (Fin.last S.length)).operation y) ∧
      NoProperCenter (((S.nativeRenameStrategy e hinj).stages (Fin.last S.length)).operation y)) :
    ∀ x∈P.toScoped.vars,NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x) ∧
      NoProperCenter ((S.stages (Fin.last S.length)).operation x) := by
  have hback : ∀ x∈P.toScoped.vars,
      NoProperBinaryAbsorber ((((S.nativeRenameStrategy e hinj).stages (Fin.last S.length)).comap e).operation x) ∧
      NoProperCenter ((((S.nativeRenameStrategy e hinj).stages (Fin.last S.length)).comap e).operation x) :=
    fun x _ => h (e x) (Finset.mem_univ _)
  rw [S.nativeRenameStrategy_stage_comap e hinj] at hback
  exact hback

private def nativePrioritizedStep_readback
    (S : ReductionStrategy P.toScoped w) (e : X≃Fin n)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (kind : ReductionKind) (hkind : kind≠.linear) (B : ClosedDomains (X := Fin n) w)
    (hmin : IsMinimalReductionOfType (P.renameVariables e).toScoped kind
      ((S.nativeRenameStrategy e hinj).stages (Fin.last S.length)) B)
    (hproper : IsProperReduction (P.renameVariables e).toScoped
      ((S.nativeRenameStrategy e hinj).stages (Fin.last S.length)) B)
    (hone : ((P.renameVariables e).toScoped.withDomains B.domains).IsOneConsistent)
    (hne : ((P.renameVariables e).toScoped.withDomains B.domains).NonemptyDomains)
    (hcentral : kind=.central → ∀ y∈(P.renameVariables e).toScoped.vars,
      NoProperBinaryAbsorber (((S.nativeRenameStrategy e hinj).stages (Fin.last S.length)).operation y))
    (hpc : kind=.pc → ∀ y∈(P.renameVariables e).toScoped.vars,
      NoProperBinaryAbsorber (((S.nativeRenameStrategy e hinj).stages (Fin.last S.length)).operation y) ∧
      NoProperCenter (((S.nativeRenameStrategy e hinj).stages (Fin.last S.length)).operation y)) :
    NativePrioritizedNonlinearStep S where
  kind := kind
  nonlinear := hkind
  target := B.comap e
  minimal := by
    have h := hmin.comap (Q := P.toScoped) e (fun _ _ => Finset.mem_univ _)
    rw [S.nativeRenameStrategy_stage_comap e hinj] at h
    exact h
  proper := by
    obtain ⟨y,hy,hneq⟩ := hproper
    refine ⟨e.symm y,Finset.mem_univ _,?_⟩
    intro heq
    apply hneq
    change B.domains y=(S.stages (Fin.last S.length)).domains (e.symm y)
    simpa only [ClosedDomains.comap,Equiv.apply_symm_apply] using heq
  oneConsistent := by
    have hBA : ∀ y,B.domains y⊆A (e.symm y) := fun y =>
      (hmin.1.1 y).trans ((S.nativeRenameStrategy e hinj).stage_subset_original (Fin.last S.length) y)
    exact P.toScoped_rename_withDomains_oneConsistent_readback e B.domains hBA hone
  nonempty := fun x _ => hne (e x) (Finset.mem_univ _)
  central_noBinary := fun hk => renamed_noBinary_readback S e hinj (hcentral hk)
  pc_noBC := fun hk => renamed_noBC_readback S e hinj (hpc hk)

theorem exists_native_prioritized_nonlinear_or_all_linear_kernels
    (S : ReductionStrategy P.toScoped w) (e : X≃Fin n)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hP : P.PreservedBy (fun x => restrictedOperation (hA x)))
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hcycle : (P.renameVariables e).toScoped.IsCycleConsistent) :
    Nonempty (NativePrioritizedNonlinearStep S) ∨
    ((∀ x∈P.toScoped.vars,NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x) ∧
      NoProperCenter ((S.stages (Fin.last S.length)).operation x)) ∧
      ∀ x∈P.toScoped.vars,1<((S.stages (Fin.last S.length)).domains x).card →
        linearKernel ((S.stages (Fin.last S.length)).operation x)≠⊤) := by
  have htables := (P.renameVariables e).toScoped_constraints_closed (fun y => hA (e.symm y))
    (P.renameVariables_preserved e hP)
  rcases (S.nativeRenameStrategy e hinj).exists_next_prioritized_nonlinear_or_all_linear_kernels
      hw hr htables hcycle with hba | hc | hpc | hlinear
  · obtain ⟨B,hmin,hproper,hone,hne⟩ := hba
    exact Or.inl ⟨nativePrioritizedStep_readback S e hinj .absorbing (by decide) B
      hmin hproper hone hne (by intro h; contradiction) (by intro h; contradiction)⟩
  · obtain ⟨hno,B,hmin,hproper,hone,hne⟩ := hc
    exact Or.inl ⟨nativePrioritizedStep_readback S e hinj .central (by decide) B
      hmin hproper hone hne (fun _ => hno) (by intro h; contradiction)⟩
  · obtain ⟨hno,B,hmin,hproper,hone,hne⟩ := hpc
    exact Or.inl ⟨nativePrioritizedStep_readback S e hinj .pc (by decide) B
      hmin hproper hone hne (by intro h; contradiction) (fun _ => hno)⟩
  · right
    refine ⟨renamed_noBC_readback S e hinj hlinear.1,?_⟩
    have hback : ∀ x∈P.toScoped.vars,
        1<((((S.nativeRenameStrategy e hinj).stages (Fin.last S.length)).comap e).domains x).card →
        linearKernel ((((S.nativeRenameStrategy e hinj).stages (Fin.last S.length)).comap e).operation x)≠⊤ :=
      fun x _ hx => hlinear.2 (e x) (Finset.mem_univ _) hx
    rw [S.nativeRenameStrategy_stage_comap e hinj] at hback
    exact hback

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
