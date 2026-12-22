import ImpDichotomy.CSP.ScopedWeakeningIrreducibility
import ImpDichotomy.CSP.NativeScopedSystems
import ImpDichotomy.CSP.ConstraintSemantics

/-!
# Native scope-and-predicate weakening preserves physical irreducibility

Nonempty current carriers extend each actual admissible local row to a
typed global assignment. The native implication therefore gives actual
row inclusion into the weakened table. No claim is made for raw original
rows outside the current domains.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {A : X→Finset D}

namespace Constraint

theorem exists_assignment_of_admissible_physical_row
    (c : Constraint X (fun x => (A x : Set D)))
    (hne : ∀ x,(A x).Nonempty) (row : c.toScoped.scope→D)
    (hrow : c.toScoped.Admissible A row) :
    ∃ a : ∀ x,(A x : Set D),∀ x : c.toScoped.scope,(a x.val).val=row x := by
  classical
  choose default hdefault using hne
  let a : ∀ x,(A x : Set D) := fun x =>
    if hx : x∈c.toScoped.scope then ⟨row ⟨x,hx⟩,hrow ⟨x,hx⟩⟩ else ⟨default x,hdefault x⟩
  refine ⟨a,?_⟩
  intro x
  simp only [a,dif_pos x.property]

theorem WeakerOrEquivalent.toScoped_localWeakening
    {c d : Constraint X (fun x => (A x : Set D))} (h : d.WeakerOrEquivalent c)
    (hne : ∀ x,(A x).Nonempty) : c.toScoped.IsLocalWeakening d.toScoped A := by
  have hscope : d.toScoped.scope⊆c.toScoped.scope := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj⟩ := h.1 ⟨i,rfl⟩
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  refine ⟨hscope,?_⟩
  intro row hrow hadm
  obtain ⟨a,ha⟩ := c.exists_assignment_of_admissible_physical_row hne row hadm
  have hc : c.Satisfies a := by
    apply (c.toScoped_satisfies_assignment_iff a).mp
    rwa [show (fun x : c.toScoped.scope => (a x.val).val)=row from funext ha]
  have hd := (d.toScoped_satisfies_assignment_iff a).mpr (h.2 hc)
  have heq : (fun x : d.toScoped.scope => (a x.val).val)=
      (fun x : d.toScoped.scope => row ⟨x.val,hscope x.property⟩) :=
    funext (fun x => ha ⟨x.val,hscope x.property⟩)
  rwa [heq] at hd

end Constraint

variable [Fintype X] {m l : ℕ}

theorem System.toScoped_isWeakeningFamily
    {P : System X (fun x => (A x : Set D)) m}
    {Q : System X (fun x => (A x : Set D)) l}
    (hne : ∀ x,(A x).Nonempty)
    (hweak : ∀ j,∃ i,(Q.constraint j).WeakerOrEquivalent (P.constraint i)) :
    Q.toScoped.IsWeakeningFamily P.toScoped := by
  refine ⟨Finset.Subset.refl _,fun _ _ => rfl,?_⟩
  intro d hd
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hd
  obtain ⟨i,hi⟩ := hweak j
  exact ⟨(P.constraint i).toScoped,List.mem_ofFn.mpr ⟨i,rfl⟩,hi.toScoped_localWeakening hne⟩

theorem System.toScoped_irreducible_of_weaker
    {P : System X (fun x => (A x : Set D)) m}
    {Q : System X (fun x => (A x : Set D)) l}
    (hne : ∀ x,(A x).Nonempty)
    (hweak : ∀ j,∃ i,(Q.constraint j).WeakerOrEquivalent (P.constraint i))
    (hP : P.toScoped.IsIrreducible) : Q.toScoped.IsIrreducible :=
  (System.toScoped_isWeakeningFamily hne hweak).irreducible hP

end ImpDichotomy.CSP.Heterogeneous
