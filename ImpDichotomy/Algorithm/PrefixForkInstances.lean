import ImpDichotomy.Algebra.MaltsevGeneration
import ImpDichotomy.Complexity.Syntax
import ImpDichotomy.Reduction.Canonical
import ImpDichotomy.Reduction.PinLists

/-!
# Literal two-copy CSP instances witnessing prefix forks

The first copy uses the first n slots. The second copy shares precisely the
positions before the fork and uses slot n+j at every later position. All
2n slots remain declared, including unused prefix slots of the second copy.
No equality relation, inhabitant, or additional relation name is introduced.
-/

namespace ImpDichotomy.Algorithm.PrefixForkInstances

open Complexity Algebra

variable {D : Type} {Γ : Language D} {n d : ℕ}

def declarations (n : ℕ) : List Unit := List.replicate (n+n) ()

def first (n : ℕ) (x : Fin n) : Fin (declarations n).length :=
  ⟨x.val,by simp only [declarations,List.length_replicate]; omega⟩

def second (i x : Fin n) : Fin (declarations n).length :=
  ⟨if x.val < i.val then x.val else n+x.val,by
    simp only [declarations,List.length_replicate]
    split  <;> omega⟩

theorem second_before (i x : Fin n) (h : x.val < i.val) : second i x=first n x := by
  apply Fin.ext
  simp only [second,first,if_pos h]

def problem (P : Instance Γ (Fin n)) (i : Fin n) : Instance Γ (Fin (declarations n).length) :=
  (P.renameVariables (first n)).append (P.renameVariables (second i))

def input (q : Input Γ d) (i : Fin q.declarations.length) : Input Γ 0 :=
  ⟨declarations q.declarations.length,(problem q.instance i).constraints,⟨[]⟩⟩

def pins (i : Fin n) (a b : D) : List (Fin (declarations n).length×D) :=
  [(first n i,a),(second i i,b)]

def join (φ ψ : Fin n→D) (z : Fin (declarations n).length) : D :=
  if h : z.val < n then φ ⟨z.val,h⟩ else ψ ⟨z.val-n,by
    have hz := z.isLt
    simp only [declarations,List.length_replicate] at hz
    omega⟩

theorem join_first (φ ψ : Fin n→D) (x : Fin n) : join φ ψ (first n x)=φ x := by
  simp only [join,first,x.isLt,dif_pos]

theorem join_second (φ ψ : Fin n→D) (i : Fin n)
    (hprefix : ∀x : Fin n,x.val < i.val→φ x=ψ x) (x : Fin n) :
    join φ ψ (second i x)=ψ x := by
  by_cases h : x.val < i.val
  · rw [second_before i x h,join_first]
    exact hprefix x h
  · have hn : ¬n+x.val < n := by omega
    simp [second,h,join,hn]

@[simp] theorem problem_solutions (P : Instance Γ (Fin n)) (i : Fin n)
    (assignment : Fin (declarations n).length→D) :
    assignment∈(problem P i).Solutions ↔
      assignment∘first n∈P.Solutions ∧ assignment∘second i∈P.Solutions := by
  simp only [problem,Instance.mem_solutions_append,Instance.mem_solutions_renameVariables]

theorem fork_iff_pinned_satisfiable (P : Instance Γ (Fin n)) (i : Fin n) (a b : D) :
    PrefixFork P.Solutions i a b ↔ Reduction.PinListSatisfiable (problem P i) (pins i a b) := by
  constructor
  · rintro ⟨φ,hφ,ψ,hψ,hprefix,ha,hb⟩
    refine ⟨join φ ψ,?_,?_⟩
    · apply (problem_solutions P i _).mpr
      have hfirst : join φ ψ∘first n=φ := funext (join_first φ ψ)
      have hsecond : join φ ψ∘second i=ψ := funext (join_second φ ψ i hprefix)
      rw [hfirst,hsecond]
      exact ⟨hφ,hψ⟩
    · intro x c hc
      rcases List.mem_cons.mp hc with heq|hc
      · have heq' := Prod.mk.inj heq
        rcases heq' with ⟨rfl,rfl⟩
        exact (join_first φ ψ i).trans ha
      · rcases List.mem_singleton.mp hc with ⟨⟩
        exact (join_second φ ψ i hprefix i).trans hb
  · rintro ⟨assignment,hassignment,hpins⟩
    obtain ⟨hfirst,hsecond⟩ := (problem_solutions P i assignment).mp hassignment
    refine ⟨assignment∘first n,hfirst,assignment∘second i,hsecond,?_,?_,?_⟩
    · intro x hx
      exact congrArg assignment (second_before i x hx).symm
    · exact hpins (first n i) a (by simp [pins])
    · exact hpins (second i i) b (by simp [pins])

end ImpDichotomy.Algorithm.PrefixForkInstances
