import ImpDichotomy.CSP.CrucialIncidence
import ImpDichotomy.CSP.ConnectedPrimeExtensions

/-! # Actual variable paths supplied by cruciality's incidence connectedness -/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X : Type} {A : X → Type} {m r : ℕ} {P : System X A m}

theorem System.path_of_incidence_connected {j j' : Fin m}
    (h : Relation.ReflTransGen P.SharesVariable j j')
    (i : (P.constraint j).Index) (i' : (P.constraint j').Index) :
    Nonempty (ConstraintPath P ((P.constraint j).scope i) ((P.constraint j').scope i')) := by
  induction h with
  | refl => exact ⟨.step j i i'⟩
  | @tail q q' hpath hedge ih =>
      obtain ⟨u, v, heq⟩ := hedge
      obtain ⟨path⟩ := ih u
      exact ⟨path.append ((ConstraintPath.transport (P := P) heq).append (.step q' v i'))⟩

theorem System.IsCrucial.path_between_occurring
    [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin r → A x) → A x} {D : ∀ x, Set (A x)} (hcr : P.IsCrucial w D)
    {x y : X} (hx : P.Occurs x) (hy : P.Occurs y) : Nonempty (ConstraintPath P x y) := by
  obtain ⟨⟨j, i⟩, hi⟩ := hx
  obtain ⟨⟨j', i'⟩, hi'⟩ := hy
  obtain ⟨path⟩ := P.path_of_incidence_connected (hcr.incidence_connected j j') i i'
  exact ⟨(ConstraintPath.transport (P := P) hi.symm).append (path.append (.transport hi'))⟩

end ImpDichotomy.CSP.Heterogeneous
