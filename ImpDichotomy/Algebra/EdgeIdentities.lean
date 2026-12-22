import ImpDichotomy.Algebra.Homomorphisms

/-! # Edge identities and the auxiliary minority operations

The auxiliary identities are those of Lemma 3.5 of Idziak et al., and
Lemma 2.13 of Berman et al.  Their construction from actual edge terms is
separate from the representation argument that uses these identities.
-/

namespace ImpDichotomy.Algebra

open scoped Classical

variable {D : Type} {k : ℕ}

structure IsEdgeOperation (t : (Fin (k+1) → D) → D) : Prop where
  first : ∀ x y,t (fun j => if j.val=0 ∨ j.val=1 then y else x)=x
  second : ∀ x y,t (fun j => if j.val=0 ∨ j.val=2 then y else x)=x
  later : ∀ (j : Fin (k+1)),3≤j.val → ∀ x y,
    t (Function.update (fun _ => x) j y)=x

theorem IsEdgeOperation.isIdempotent {t : (Fin (k+1) → D) → D}
    (ht : IsEdgeOperation t) : IsIdempotent t := by
  intro x
  simpa only [ite_self] using ht.first x x

theorem IsEdgeOperation.of_first {t : (Fin (k+1) → D) → D}
    (ht : IsEdgeOperation t) (v : Fin (k+1) → D) (x y : D)
    (hv : ∀ j,v j=if j.val=0 ∨ j.val=1 then y else x) : t v=x := by
  rw [show v=(fun j => if j.val=0 ∨ j.val=1 then y else x) from funext hv]
  exact ht.first x y

theorem IsEdgeOperation.of_second {t : (Fin (k+1) → D) → D}
    (ht : IsEdgeOperation t) (v : Fin (k+1) → D) (x y : D)
    (hv : ∀ j,v j=if j.val=0 ∨ j.val=2 then y else x) : t v=x := by
  rw [show v=(fun j => if j.val=0 ∨ j.val=2 then y else x) from funext hv]
  exact ht.second x y

theorem IsEdgeOperation.of_singleton {t : (Fin (k+1) → D) → D}
    (ht : IsEdgeOperation t) (v : Fin (k+1) → D) (x : D)
    (j : Fin (k+1)) (hj : 3≤j.val) (hv : ∀ l,l≠j → v l=x) : t v=x := by
  rw [show v=Function.update (fun _ => x) j (v j) by
    funext l
    by_cases hl : l=j
    · subst l; simp
    · simpa [hl] using hv l hl]
  exact ht.later j hj x (v j)

structure EdgeAuxiliaryIdentities
    (d : (Fin 2 → D) → D) (p : (Fin 3 → D) → D)
    (s : (Fin k → D) → D) : Prop where
  p_right : ∀ x y,p ![x,y,y]=x
  p_left : ∀ x y,p ![x,x,y]=d ![x,y]
  d_repeat : ∀ x y,d ![x,d ![x,y]]=d ![x,y]
  s_first : ∀ x y,s (fun j => if j.val=0 then y else x)=d ![x,y]
  s_later : ∀ (j : Fin k),0<j.val → ∀ x y,
    s (Function.update (fun _ => x) j y)=x

theorem EdgeAuxiliaryIdentities.d_idempotent
    {d : (Fin 2 → D) → D} {p : (Fin 3 → D) → D} {s : (Fin k → D) → D}
    (h : EdgeAuxiliaryIdentities d p s) (x : D) : d ![x,x]=x :=
  (h.p_left x x).symm.trans (h.p_right x x)

theorem EdgeAuxiliaryIdentities.s_of_agrees_except
    {d : (Fin 2 → D) → D} {p : (Fin 3 → D) → D} {s : (Fin k → D) → D}
    (h : EdgeAuxiliaryIdentities d p s) (v : Fin k → D) (x : D)
    (j : Fin k) (hj : 0<j.val) (hv : ∀ l,l≠j → v l=x) : s v=x := by
  rw [show v=Function.update (fun _ => x) j (v j) by
    funext l
    by_cases hl : l=j
    · subst l; simp
    · simpa [hl] using hv l hl]
  exact h.s_later j hj x (v j)

end ImpDichotomy.Algebra
