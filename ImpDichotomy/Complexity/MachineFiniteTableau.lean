import ImpDichotomy.Complexity.MachineMicroTableau

/-!
# Genuine finite carriers for verifier tableau variables

Control/state and entire stack columns have fixed finite carriers depending
only on the source verifier. Packing an actual primitive trajectory loses
no information. These carriers will be the domain of the local finite CSP.
-/

namespace ImpDichotomy.Complexity.TM2Micro

open Turing

def PackedControl (tm : FinTM2) := Control tm × tm.σ
def PackedColumn (tm : FinTM2) := ∀ k, Option (FiniteReachableAlphabet.Letter tm k)

noncomputable instance packedControlFintype (tm : FinTM2) : Fintype (PackedControl tm) := by
  letI := tm.σFin
  unfold PackedControl
  infer_instance

noncomputable instance packedColumnFintype (tm : FinTM2) : Fintype (PackedColumn tm) := by
  letI := tm.kFin
  unfold PackedColumn
  infer_instance

def unpackControl (tm : FinTM2) (c : PackedControl tm) : Option tm.Stmt × tm.σ :=
  (c.1.val,c.2)

def unpackColumn (tm : FinTM2) (c : PackedColumn tm) : ∀ k, Option (tm.Γ k) :=
  fun k => (c k).map Subtype.val

theorem unpackControl_injective (tm : FinTM2) : Function.Injective (unpackControl tm) := by
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg (fun p : Option tm.Stmt × tm.σ => p.1) h))
    (congrArg (fun p : Option tm.Stmt × tm.σ => p.2) h)

theorem unpackColumn_injective (tm : FinTM2) : Function.Injective (unpackColumn tm) := by
  intro a b h
  funext k
  have hk := congrFun h k
  exact Option.map_injective Subtype.val_injective hk

def packControl (tm : FinTM2) (c : Cfg tm.Γ tm.Λ tm.σ) (hc : c.l ∈ controls tm) : PackedControl tm :=
  (⟨c.l,hc⟩,c.var)

def packColumn (tm : FinTM2) (S : ∀ k, List (tm.Γ k))
    (hc : FiniteReachableAlphabet.Legal (FiniteReachableAlphabet.alphabet tm) S) (i : ℕ) : PackedColumn tm :=
  fun k => match h : (S k)[i]? with
  | none => none
  | some a => some ⟨a,hc k a (List.mem_of_getElem? h)⟩

@[simp] theorem unpack_packControl (tm : FinTM2) (c : Cfg tm.Γ tm.Λ tm.σ) (hc : c.l ∈ controls tm) :
    unpackControl tm (packControl tm c hc) = (c.l,c.var) := rfl

@[simp] theorem unpack_packColumn (tm : FinTM2) (S : ∀ k, List (tm.Γ k))
    (hc : FiniteReachableAlphabet.Legal (FiniteReachableAlphabet.alphabet tm) S) (i : ℕ) :
    unpackColumn tm (packColumn tm S hc i) = cells S i := by
  funext k
  unfold unpackColumn packColumn
  split
  · rename_i hnone
    simpa only [cells, Option.map_none] using hnone.symm
  · rename_i a hsome
    simpa only [cells, Option.map_some] using hsome.symm

structure FiniteTableau (tm : FinTM2) (height time : ℕ) where
  state : Fin (time+1) → PackedControl tm
  column : Fin (time+1) → Fin (height+1) → PackedColumn tm

def FiniteTableau.unpack (tm : FinTM2) {H T : ℕ} (P : FiniteTableau tm H T) : Tableau tm.Γ tm.Λ tm.σ H T :=
  ⟨fun t => unpackControl tm (P.state t),fun t i => unpackColumn tm (P.column t i)⟩

def finiteTrajectory (tm : FinTM2) (input : List (tm.Γ tm.k₀)) (H T : ℕ) : FiniteTableau tm H T where
  state t := packControl tm (run tm.m t.val (embed tm.m (initList tm input))) (input_run_control tm input t.val)
  column t i := packColumn tm (run tm.m t.val (embed tm.m (initList tm input))).stk
    (input_run_letters tm input t.val) i.val

theorem finiteTrajectory_unpack (tm : FinTM2) (input : List (tm.Γ tm.k₀)) (H T : ℕ) :
    FiniteTableau.unpack tm (finiteTrajectory tm input H T) = trajectory tm.m (embed tm.m (initList tm input)) H T := by
  unfold FiniteTableau.unpack finiteTrajectory trajectory
  apply congrArg₂ Tableau.mk
  · rfl
  · funext t i
    exact unpack_packColumn tm (run tm.m t.val (embed tm.m (initList tm input))).stk
      (input_run_letters tm input t.val) i.val

end ImpDichotomy.Complexity.TM2Micro
