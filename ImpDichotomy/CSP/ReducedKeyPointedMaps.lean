import ImpDichotomy.CSP.KeyRetractPermutations

/-!
# Pointed maps on reduced key-relation cores

An actual discrete interpolation between two coordinate repairs of an
essential tuple constructs a preserving vector taking that tuple outside
the relation. Unique completion forces one of these interpolation steps
to fail. At every other coordinate this vector is exactly the basic WNU
pointed map. Minimum-retract permutations then prove its bijectivity.
This is the reduced-table version of arXiv:1501.04597v2, Lemma 7.10.
-/

namespace ImpDichotomy.CSP.Relations.KeyRetracts

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ}

def interpolation (w : ∀ i,(Fin k → A i) → A i) (u v : ∀ i,A i) (t : ℕ) : ∀ i,A i :=
  fun i => w i (fun slot => if slot.val<t then u i else v i)

def insertionVector (w : ∀ i,(Fin k → A i) → A i) (u v : ∀ i,A i) (q : Fin k) : UnaryVector A :=
  fun i x => w i (fun slot => if slot.val<q.val then u i else if slot=q then x else v i)

theorem interpolation_mem {w : ∀ i,(Fin k → A i) → A i} {R : Set (∀ i,A i)}
    (hR : IsSubuniverse (productOperation w) R) {u v : ∀ i,A i} (hu : u ∈ R) (hv : v ∈ R)
    (t : ℕ) : interpolation w u v t ∈ R := by
  have h := hR (fun slot => if slot.val<t then u else v)
    (fun slot => by dsimp only; split_ifs <;> assumption)
  have heq : interpolation w u v t=productOperation w (fun slot => if slot.val<t then u else v) := by
    funext i
    apply congrArg (w i)
    funext slot
    dsimp only
    split_ifs <;> rfl
  exact heq.symm ▸ h

theorem insertionVector_preserves {w : ∀ i,(Fin k → A i) → A i} {R : Set (∀ i,A i)}
    (hR : IsSubuniverse (productOperation w) R) {u v : ∀ i,A i} (hu : u ∈ R) (hv : v ∈ R)
    (q : Fin k) : PreservesVector R (insertionVector w u v q) := by
  intro a ha
  have h := hR (fun slot => if slot.val<q.val then u else if slot=q then a else v)
    (fun slot => by dsimp only; split_ifs <;> assumption)
  have heq : applyVector (insertionVector w u v q) a=
      productOperation w (fun slot => if slot.val<q.val then u else if slot=q then a else v) := by
    funext i
    apply congrArg (w i)
    funext slot
    dsimp only
    split_ifs <;> rfl
  exact heq.symm ▸ h

theorem exists_insertion_outside [DecidableEq I]
    {w : ∀ i,(Fin k → A i) → A i} {R : Set (∀ i,A i)}
    (hR : IsSubuniverse (productOperation w) R) (hw : ∀ i,IsIdempotent (w i))
    (hunique : ∀ i,∀ a ∈ R,∀ b ∈ R,(∀ l,l≠i → a l=b l) → a i=b i)
    {α : ∀ i,A i} (hα : IsEssentialTuple R α) (j l : I) (hjl : j≠l) :
    ∃ u v : ∀ i,A i,u ∈ R ∧ v ∈ R ∧
      (∀ i,i≠j → u i=α i) ∧ (∀ i,i≠l → v i=α i) ∧
      ∃ q : Fin k,applyVector (insertionVector w u v q) α ∉ R := by
  obtain ⟨b,hb⟩ := hα.2 j
  obtain ⟨c,hc⟩ := hα.2 l
  let u := Function.update α j b
  let v := Function.update α l c
  have hu (i : I) (hi : i≠j) : u i=α i := Function.update_of_ne hi _ _
  have hv (i : I) (hi : i≠l) : v i=α i := Function.update_of_ne hi _ _
  refine ⟨u,v,hb,hc,hu,hv,?_⟩
  by_contra hnone
  have hall (q : Fin k) : applyVector (insertionVector w u v q) α ∈ R := by
    by_contra hnot
    exact hnone ⟨q,hnot⟩
  have hstep (t : ℕ) (ht : t<k) : interpolation w u v t j=interpolation w u v (t+1) j := by
    let q : Fin k := ⟨t,ht⟩
    have hsame (i : I) (hi : i≠j) :
        applyVector (insertionVector w u v q) α i=interpolation w u v (t+1) i := by
      apply congrArg (w i)
      funext slot
      change (if slot.val<t then u i else if slot=q then α i else v i)=
        (if slot.val<t+1 then u i else v i)
      by_cases hs : slot.val<t
      · simp only [hs,if_true,show slot.val<t+1 by omega]
      · by_cases he : slot=q
        · subst slot
          simp only [q,lt_self_iff_false,if_false,if_true,hu i hi]
          simp only [show t<t+1 by omega,if_true]
        · have hval : slot.val≠t := fun e => he (Fin.ext e)
          simp only [hs,if_false,he,show ¬slot.val<t+1 by omega]
    have h := hunique j _ (hall q) _ (interpolation_mem hR hb hc (t+1)) hsame
    have hfirst : applyVector (insertionVector w u v q) α j=interpolation w u v t j := by
      apply congrArg (w j)
      funext slot
      change (if slot.val<t then u j else if slot=q then α j else v j)=
        (if slot.val<t then u j else v j)
      by_cases hs : slot.val<t
      · simp only [hs,if_true]
      · simp only [hs,if_false]
        split_ifs <;> simp only [hv j hjl]
    exact hfirst.symm.trans h
  have hchain (n : ℕ) (hn : n≤k) : interpolation w u v 0 j=interpolation w u v n j := by
    induction n with
    | zero => rfl
    | succ n ih => exact (ih (by omega)).trans (hstep n (by omega))
  have heq : α j=b := by
    have h := hchain k le_rfl
    have hzero : interpolation w u v 0 j=v j := by
      simp only [interpolation,Nat.not_lt_zero,if_false]
      exact hw j (v j)
    have hlast : interpolation w u v k j=u j := by
      simp only [interpolation,Fin.isLt,if_true]
      exact hw j (u j)
    rw [hzero,hlast,hv j hjl] at h
    simpa only [u,Function.update_self] using h
  apply hα.1
  have hequ : u=α := by
    change Function.update α j b=α
    rw [← heq,Function.update_eq_self]
  exact hequ ▸ hb

theorem insertionVector_eq_pointed
    {w : ∀ i,(Fin k → A i) → A i}
    {u v α : ∀ i,A i} (i : I) (hu : u i=α i) (hv : v i=α i) (q : Fin k) :
    insertionVector w u v q i=fun x => pointed (w i) q (α i) x := by
  funext x
  apply congrArg (w i)
  funext slot
  change (if slot.val<q.val then u i else if slot=q then x else v i)=
    (if slot=q then x else α i)
  by_cases he : slot=q
  · subst slot
    simp only [lt_self_iff_false,if_false,if_true]
  · simp only [he,if_false,hu,hv,ite_self]

end ImpDichotomy.CSP.Relations.KeyRetracts
