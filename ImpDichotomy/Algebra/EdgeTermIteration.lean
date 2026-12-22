import ImpDichotomy.Algebra.EdgeIdentities
import ImpDichotomy.Algebra.FiniteFunctionIterates

/-! # Syntactic first-variable iteration for edge operations

This implements the first-variable iteration used in Berman et al.,
Lemma 2.13, without adding an external stabilization theorem. The finite
self-map stabilization lemma was proved in `FiniteFunctionIterates`.
-/

namespace ImpDichotomy.Algebra.EdgeTerms

variable {D : Type} {a m k : ℕ}

def firstIterate (hm : 0 < m) (r : AlgebraTerm a (Fin m)) : ℕ → AlgebraTerm a (Fin m)
  | 0 => .var ⟨0,hm⟩
  | n+1 => r.substitute (fun i => if i.val=0 then firstIterate hm r n else .var i)

theorem eval_firstIterate (hm : 0 < m) (r : AlgebraTerm a (Fin m))
    (t : (Fin a → D) → D) (n : ℕ) (v : Fin m → D) :
    (firstIterate hm r n).eval t v =
      (fun x => r.eval t (Function.update v ⟨0,hm⟩ x))^[n] (v ⟨0,hm⟩) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [firstIterate,AlgebraTerm.eval_substitute,Function.iterate_succ_apply']
    apply congrArg (fun assignment => r.eval t assignment)
    funext i
    by_cases hi : i.val=0
    · have he : i=⟨0,hm⟩ := Fin.ext hi
      subst i
      simp only [ite_true,Function.update_self]
      exact ih
    · have he : i≠⟨0,hm⟩ := fun h => hi (congrArg Fin.val h)
      simp only [hi,ite_false,AlgebraTerm.eval,Function.update_of_ne he]

def rVariable (hk : 2 ≤ k) (j : Fin (k+1)) : Fin k :=
  if h : j.val=0 then ⟨1,by omega⟩ else ⟨j.val-1,by omega⟩

def rTerm (hk : 2 ≤ k) : AlgebraTerm (k+1) (Fin k) :=
  .node (fun j => .var (rVariable hk j))

def eTerm (k : ℕ) : AlgebraTerm (k+1) (Fin 2) :=
  .node (fun j => if j.val=1 then .var 0 else .var 1)

def eOperation (t : (Fin (k+1) → D) → D) (x y : D) : D :=
  t (fun j => if j.val=1 then x else y)

@[simp] theorem eval_rTerm (hk : 2 ≤ k) (t : (Fin (k+1) → D) → D) (v : Fin k → D) :
    (rTerm hk).eval t v = t (fun j => v (rVariable hk j)) := rfl

@[simp] theorem eval_eTerm (t : (Fin (k+1) → D) → D) (v : Fin 2 → D) :
    (eTerm k).eval t v = eOperation t (v 0) (v 1) := by
  apply congrArg t
  funext j
  by_cases hj : j.val=1 <;> simp [AlgebraTerm.eval,hj]

theorem eval_eIterate (t : (Fin (k+1) → D) → D) (n : ℕ) (x y : D) :
    (firstIterate (by omega : 0 < 2) (eTerm k) n).eval t ![x,y] =
      (fun z => eOperation t z y)^[n] x := by
  rw [eval_firstIterate]
  have he : (fun z => (eTerm k).eval t (Function.update ![x,y] ⟨0,by omega⟩ z)) =
      (fun z => eOperation t z y) := by
    funext z
    simp only [eval_eTerm]
    simp
  rw [he]
  rfl

theorem eOperation_diagonal {t : (Fin (k+1) → D) → D} (ht : IsEdgeOperation t) (x : D) :
    eOperation t x x=x := by
  simpa only [eOperation,ite_self] using ht.isIdempotent x

theorem r_first (hk : 2 ≤ k) (t : (Fin (k+1) → D) → D) (x y z : D) :
    (rTerm hk).eval t (Function.update (fun i => if i.val=0 then y else x) ⟨0,by omega⟩ z) =
      eOperation t z x := by
  rw [eval_rTerm]
  apply congrArg t
  funext j
  by_cases h0 : j.val=0
  · simp [rVariable,h0]
  · have he : (rVariable hk j).val=0 ↔ j.val=1 := by
      simp only [rVariable,dif_neg h0]
      omega
    by_cases h1 : j.val=1
    · have hr : rVariable hk j=⟨0,by omega⟩ := Fin.ext (he.mpr h1)
      rw [hr,Function.update_self]
      simp [h1]
    · have hr : rVariable hk j≠⟨0,by omega⟩ := by
        intro h
        exact h1 (he.mp (congrArg Fin.val h))
      simp only [Function.update_of_ne hr,he,h1,ite_false]

theorem r_later (hk : 2 ≤ k) {t : (Fin (k+1) → D) → D} (ht : IsEdgeOperation t)
    (j : Fin k) (hj : 0 < j.val) (x y : D) :
    (rTerm hk).eval t (Function.update (fun _ => x) j y)=x := by
  rw [eval_rTerm]
  by_cases h1 : j.val=1
  · apply ht.of_second _ x y
    intro l
    have he : rVariable hk l=j ↔ l.val=0 ∨ l.val=2 := by
      simp only [rVariable]
      split_ifs with h0
      · simp [Fin.ext_iff,h1,h0]
      · simp only [Fin.ext_iff,h1]
        omega
    simp only [Function.update_apply,he]
  · let l : Fin (k+1) := ⟨j.val+1,by omega⟩
    apply ht.of_singleton _ x l (by dsimp [l]; omega)
    intro q hq
    have hneq : rVariable hk q≠j := by
      intro he
      have hev := congrArg Fin.val he
      unfold rVariable at hev
      split_ifs at hev with h0
      · exact h1 hev.symm
      · apply hq
        apply Fin.ext
        dsimp [l]
        dsimp at hev
        omega
    exact Function.update_of_ne hneq _ _

end ImpDichotomy.Algebra.EdgeTerms
