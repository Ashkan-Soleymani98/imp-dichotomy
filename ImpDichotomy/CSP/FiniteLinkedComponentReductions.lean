import ImpDichotomy.CSP.FiniteLinkedComponentAlgebras

/-! # The actual smaller nonlinear reduction in the nonlinked case

This constructs the finite closed component, the nonempty one-consistent
intersection with the given reduction, and its actual common-term
absorbing or central certificates. The component's subdirectness is
derived from irreducibility and cruciality in the preceding module.
The smaller-instance induction is deliberately not assumed here.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D}

def ClosedDomains.intersect (A B : ClosedDomains (X := X) w) : ClosedDomains (X := X) w where
  domains := fun x => A.domains x ∩ B.domains x
  closed := by
    intro x
    simpa only [Finset.coe_inter] using (A.closed x).inter (B.closed x)

theorem ClosedDomains.relative_intersect_self (A B : ClosedDomains (X := X) w) (x : X) :
    A.relative (B.intersect A) x = A.relative B x := by
  ext a
  change (a.val ∈ B.domains x ∩ A.domains x) ↔ a.val ∈ B.domains x
  exact ⟨fun h => (Finset.mem_inter.mp h).1,
    fun h => Finset.mem_inter.mpr ⟨h, a.property⟩⟩

theorem HasReductionType.nonlinear_of_coordinate_family
    {P : ScopedInstance X D} {kind : ReductionKind}
    (hkind : kind = .absorbing ∨ kind = .central)
    {A B : ClosedDomains (X := X) w} (hsub : A.subset B)
    (hfamily : UniformStructuralFamily kind (fun x => A.operation x) (fun x => A.relative B x)) :
    HasReductionType P kind A B := by
  refine ⟨hsub, ?_⟩
  rcases hkind with rfl | rfl
  · obtain ⟨_, term, hterm⟩ := hfamily
    refine ⟨term, ?_⟩
    intro x _ args hargs exception hgood
    let args' : Fin 2 → (A.domains x : Set D) := fun i => ⟨args i, hargs i⟩
    have h := hterm x args' (fun _ => trivial) exception hgood
    change (term.eval (restrictedOperation (A.closed x)) args').val ∈ B.domains x at h
    rwa [eval_restrictedOperation] at h
  · exact fun x _ => hfamily x

end ImpDichotomy.CSP.ScopedInstance

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m : ℕ} {w : (Fin r → D) → D}

theorem System.IsCrucial.finite_component_nonlinear_reduction
    (B T : ClosedDomains (X := X) w)
    (P : System X (fun x => (B.domains x : Set D)) m)
    [∀ j, DecidableEq (P.constraint j).Index]
    (hcr : P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x))
    (hT : B.subset T) (hTne : ∀ x, (T.domains x).Nonempty)
    (hone : P.IsOneConsistentOn (fun x => B.relative T x))
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2 ≤ r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsSpecialWeakNearUnanimity w)
    {kind : ReductionKind} (hkind : kind = .absorbing ∨ kind = .central)
    (hfamily : UniformStructuralFamily kind (fun x => B.operation x) (fun x => B.relative T x))
    {x : X} (hx : P.Occurs x) (c : (B.domains x : Set D)) (hc : c.val ∈ T.domains x) :
    let C := P.activeLinkedClosedDomains B hP (by omega) hcycle hw.1.1 x c
    HasReductionType P.toScoped kind C (T.intersect C) ∧
      (P.toScoped.withDomains (T.intersect C).domains).NonemptyDomains ∧
      (P.toScoped.withDomains (T.intersect C).domains).IsOneConsistent := by
  dsimp only
  let C := P.activeLinkedClosedDomains B hP (by omega) hcycle hw.1.1 x c
  have hEne : ∀ y, (B.relative T y).Nonempty := by
    intro y
    obtain ⟨a, ha⟩ := hTne y
    exact ⟨⟨a, hT y ha⟩, ha⟩
  have hne := hcr.inter_activeLinkedDomain_nonempty hEne hone x hx c hc
  have hfamilyC := P.activeLinkedClosedDomains_nonlinear_family B T hP hr hcycle hw x c
    hkind hfamily (fun y => by
      obtain ⟨a, haT, haC⟩ := hne y
      exact ⟨a, haC, haT⟩)
  have hrelative : (fun y => C.relative (T.intersect C) y) = fun y => C.relative T y :=
    funext (fun y => C.relative_intersect_self T y)
  refine ⟨HasReductionType.nonlinear_of_coordinate_family hkind
    (fun _ => Finset.inter_subset_right) (hrelative.symm ▸ hfamilyC), ?_, ?_⟩
  · intro y _
    obtain ⟨a, haT, haC⟩ := hne y
    exact ⟨a.val, Finset.mem_inter.mpr
      ⟨haT, (P.mem_activeLinkedFiniteDomains_iff x c y a).mpr haC⟩⟩
  · apply P.toScoped_withDomains_oneConsistent
      (fun y => (T.intersect C).domains y)
      (fun y a ha => hT y (Finset.mem_inter.mp ha).1)
    intro j i a ha
    have ha' : a ∈ B.relative T ((P.constraint j).scope i) ∩
        P.activeLinkedDomain x c ((P.constraint j).scope i) :=
      ⟨(Finset.mem_inter.mp ha).1,
        (P.mem_activeLinkedFiniteDomains_iff x c _ a).mp (Finset.mem_inter.mp ha).2⟩
    obtain ⟨t, ht, hcoh, htD, hti⟩ := hone.inter_activeLinkedDomain x c j i a ha'
    exact ⟨t, ht, hcoh, fun q => Finset.mem_inter.mpr
      ⟨(htD q).1, (P.mem_activeLinkedFiniteDomains_iff x c _ (t q)).mpr (htD q).2⟩, hti⟩

end ImpDichotomy.CSP.Heterogeneous
