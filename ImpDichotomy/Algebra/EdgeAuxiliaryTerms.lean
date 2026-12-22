import ImpDichotomy.Algebra.EdgeTermIteration

/-! # Actual auxiliary terms for a finite edge algebra

This proves Berman et al., Lemma 2.13 (author manuscript, pp.11–12),
using actual terms in the single edge operation. The common finite-map
iterate is proved in this project; no result about finite algebras is an
extra premise. Stabilizing the binary specialization `e` suffices for the
displayed auxiliary identities, so the full `r` stabilization is unnecessary.
-/

namespace ImpDichotomy.Algebra.EdgeTerms

variable {D : Type} {k : ℕ}

def dTerm (k N : ℕ) : AlgebraTerm (k+1) (Fin 2) :=
  (firstIterate (by omega : 0 < 2) (eTerm k) N).substitute ![.var 1,.var 0]

def pInner (k N : ℕ) : AlgebraTerm (k+1) (Fin 3) :=
  (firstIterate (by omega : 0 < 2) (eTerm k) (N-1)).substitute ![.var 2,.var 1]

def pTerm (k N : ℕ) : AlgebraTerm (k+1) (Fin 3) :=
  .node (fun j => if j.val=0 then .var 1 else if j.val=1 then pInner k N else .var 0)

def sTerm (hk : 2 ≤ k) (N : ℕ) : AlgebraTerm (k+1) (Fin k) :=
  firstIterate (by omega) (rTerm hk) N

theorem eval_dTerm (t : (Fin (k+1) → D) → D) (N : ℕ) (v : Fin 2 → D) :
    (dTerm k N).eval t v = (fun z => eOperation t z (v 0))^[N] (v 1) := by
  rw [dTerm,AlgebraTerm.eval_substitute]
  have hv : (fun i => (![AlgebraTerm.var 1,AlgebraTerm.var 0] i).eval t v) = ![v 1,v 0] := by
    funext i
    fin_cases i <;> rfl
  rw [hv,eval_eIterate]

theorem eval_pInner (t : (Fin (k+1) → D) → D) (N : ℕ) (v : Fin 3 → D) :
    (pInner k N).eval t v = (fun z => eOperation t z (v 1))^[N-1] (v 2) := by
  rw [pInner,AlgebraTerm.eval_substitute]
  have hv : (fun i => (![AlgebraTerm.var 2,AlgebraTerm.var 1] i).eval t v) = ![v 2,v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv,eval_eIterate]

theorem eval_pTerm (t : (Fin (k+1) → D) → D) (N : ℕ) (v : Fin 3 → D) :
    (pTerm k N).eval t v = t (fun j => if j.val=0 then v 1 else if j.val=1 then
      (fun z => eOperation t z (v 1))^[N-1] (v 2) else v 0) := by
  apply congrArg t
  funext j
  by_cases h0 : j.val=0
  · simp [AlgebraTerm.eval,h0]
  · by_cases h1 : j.val=1 <;> simp [AlgebraTerm.eval,h0,h1,eval_pInner]

theorem p_right {t : (Fin (k+1) → D) → D} (ht : IsEdgeOperation t)
    (N : ℕ) (x y : D) : (pTerm k N).eval t ![x,y,y]=x := by
  rw [eval_pTerm]
  change t (fun j => if j.val=0 then y else if j.val=1 then
    (fun z => eOperation t z y)^[N-1] y else x)=x
  rw [Function.iterate_fixed (f:=fun z => eOperation t z y) (eOperation_diagonal ht y) (N-1)]
  apply ht.of_first _ x y
  intro j
  by_cases h0 : j.val=0 <;> by_cases h1 : j.val=1 <;> simp [h0,h1]

theorem p_left (t : (Fin (k+1) → D) → D) (N : ℕ) (hN : 0 < N) (x y : D) :
    (pTerm k N).eval t ![x,x,y]=(dTerm k N).eval t ![x,y] := by
  rw [eval_pTerm,eval_dTerm]
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.cons_val_fin_one]
  have hsucc : N=(N-1)+1 := by omega
  rw [hsucc,Function.iterate_succ_apply']
  apply congrArg t
  funext j
  by_cases h0 : j.val=0 <;> by_cases h1 : j.val=1 <;> simp [eOperation,h0,h1]

theorem s_first (hk : 2 ≤ k) (t : (Fin (k+1) → D) → D) (N : ℕ) (x y : D) :
    (sTerm hk N).eval t (fun j => if j.val=0 then y else x) =
      (dTerm k N).eval t ![x,y] := by
  rw [sTerm,eval_firstIterate,eval_dTerm]
  have he : (fun z => (rTerm hk).eval t
      (Function.update (fun j => if j.val=0 then y else x) ⟨0,by omega⟩ z)) =
      (fun z => eOperation t z x) := funext (r_first hk t x y)
  rw [he]
  rfl

theorem s_later (hk : 2 ≤ k) {t : (Fin (k+1) → D) → D} (ht : IsEdgeOperation t)
    (N : ℕ) (j : Fin k) (hj : 0 < j.val) (x y : D) :
    (sTerm hk N).eval t (Function.update (fun _ => x) j y)=x := by
  rw [sTerm,eval_firstIterate]
  have hj0 : j≠(⟨0,by omega⟩ : Fin k) := by
    intro h
    exact (Nat.ne_of_gt hj) (congrArg Fin.val h)
  have h0 : (Function.update (fun _ => x) j y) ⟨0,by omega⟩=x :=
    Function.update_of_ne (Ne.symm hj0) _ _
  rw [h0]
  apply Function.iterate_fixed
  have he : Function.update (Function.update (fun _ => x) j y) ⟨0,by omega⟩ x =
      Function.update (fun _ => x) j y := by
    rw [Function.update_eq_self_iff]
    exact h0.symm
  rw [he]
  exact r_later hk ht j hj x y

theorem exists_auxiliary_terms [Fintype D] (hk : 2 ≤ k)
    {t : (Fin (k+1) → D) → D} (ht : IsEdgeOperation t) :
    ∃ (d : AlgebraTerm (k+1) (Fin 2)) (p : AlgebraTerm (k+1) (Fin 3))
      (s : AlgebraTerm (k+1) (Fin k)),
      EdgeAuxiliaryIdentities (d.operation t) (p.operation t) (s.operation t) := by
  obtain ⟨N,hN,hstable⟩ := exists_uniform_idempotent_iterate (D:=D)
  refine ⟨dTerm k N,pTerm k N,sTerm hk N,?_⟩
  constructor
  · exact p_right ht N
  · exact p_left t N hN
  · intro x y
    change (dTerm k N).eval t ![x,(dTerm k N).eval t ![x,y]] =
      (dTerm k N).eval t ![x,y]
    simp only [eval_dTerm,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    exact hstable (fun z => eOperation t z x) y
  · exact s_first hk t N
  · exact s_later hk ht N

end ImpDichotomy.Algebra.EdgeTerms
