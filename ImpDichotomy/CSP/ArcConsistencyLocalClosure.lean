import ImpDichotomy.CSP.ArcConsistency
import ImpDichotomy.Algebra.Subalgebras

/-! # Arc normalization preserves operations of the actual listed tables

Only listed constraint tables need be compatible. This is necessary when
instances are coded into a fixed palette containing unrelated relations.
-/

namespace ImpDichotomy.CSP

open Algebra

variable {X D : Type} [DecidableEq X] [DecidableEq D] [Fintype D] {Γ : Language D} {m : ℕ}

omit [Fintype D] in
theorem arcFilter_isSubuniverse_of_listed (P : Instance Γ X) (w : (Fin m → D) → D)
    (domains : Domains X D) (hclosed : ∀x,IsSubuniverse w (domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → Fin (Γ.arity c.symbol) → D,
      (∀i,a i∈Γ.table c.symbol) → (fun x => w (fun i => a i x))∈Γ.table c.symbol) :
    ∀x,IsSubuniverse w (arcFilter P domains x : Set D) := by
  classical
  intro x a ha
  apply (mem_arcFilter_iff P domains x (w a)).mpr
  refine ⟨hclosed x a (fun i => ((mem_arcFilter_iff P domains x (a i)).mp (ha i)).1),?_⟩
  intro c hc
  apply (supportCheck_eq_true_iff c domains x (w a)).mpr
  intro hocc
  have hsupport (i : Fin m) : ∃u∈Γ.table c.symbol,TupleAdmissible c domains u ∧ ∀j,c.scope j=x → u j=a i :=
    (supportCheck_eq_true_iff c domains x (a i)).mp
      (((mem_arcFilter_iff P domains x (a i)).mp (ha i)).2 c hc) hocc
  choose u hu hadm hvalue using hsupport
  refine ⟨fun j => w (fun i => u i j),htables c hc u hu,⟨?_,?_⟩,?_⟩
  · intro j
    exact hclosed (c.scope j) _ (fun i => (hadm i).1 j)
  · intro j k hjk
    apply congrArg w
    funext i
    exact (hadm i).2 j k hjk
  · intro j hj
    apply congrArg w
    funext i
    exact hvalue i j hj

theorem propagate_isSubuniverse_of_listed [Fintype X] (P : Instance Γ X) (w : (Fin m → D) → D)
    (htables : ∀c∈P.constraints,∀a : Fin m → Fin (Γ.arity c.symbol) → D,
      (∀i,a i∈Γ.table c.symbol) → (fun x => w (fun i => a i x))∈Γ.table c.symbol)
    (fuel : ℕ) (domains : Domains X D) (hclosed : ∀x,IsSubuniverse w (domains x : Set D)) :
    ∀x,IsSubuniverse w ((propagate P fuel domains).domains x : Set D) := by
  induction fuel generalizing domains with
  | zero => exact hclosed
  | succ fuel ih =>
    rw [propagate]
    split_ifs
    · exact hclosed
    · exact ih _ (arcFilter_isSubuniverse_of_listed P w domains hclosed htables)

theorem stabilized_isSubuniverse_of_listed [Fintype X] (P : Instance Γ X) (w : (Fin m → D) → D)
    (domains : Domains X D) (hclosed : ∀x,IsSubuniverse w (domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → Fin (Γ.arity c.symbol) → D,
      (∀i,a i∈Γ.table c.symbol) → (fun x => w (fun i => a i x))∈Γ.table c.symbol) :
    ∀x,IsSubuniverse w ((stabilize P domains).domains x : Set D) :=
  propagate_isSubuniverse_of_listed P w htables _ domains hclosed

end ImpDichotomy.CSP
