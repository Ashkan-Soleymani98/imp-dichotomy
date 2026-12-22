import ImpDichotomy.CSP.ConstraintSemantics
import ImpDichotomy.CSP.HeterogeneousIncidences

/-! # Actual occurrences under finite constraint prefixes and name maps -/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X Y : Type} {A : X → Type} {m : ℕ}

def System.prepend (P : System X A m) (c : Constraint X A) : System X A (m+1) :=
  ⟨Fin.cases c P.constraint⟩

def Occurrence.prependHead (P : System X A m) (c : Constraint X A) (i : c.Index) :
    Occurrence (P.prepend c) := ⟨0,i⟩

def Occurrence.prependTail (P : System X A m) (c : Constraint X A) (o : Occurrence P) :
    Occurrence (P.prepend c) := ⟨o.constraint.succ,o.argument⟩

theorem Occurrence.prepend_cases (P : System X A m) (c : Constraint X A) (o : Occurrence (P.prepend c)) :
    (∃ i,o=Occurrence.prependHead P c i) ∨ ∃ q,o=Occurrence.prependTail P c q := by
  rcases o with ⟨j,i⟩
  induction j using Fin.cases with
  | zero => exact Or.inl ⟨i,rfl⟩
  | succ j => exact Or.inr ⟨⟨j,i⟩,rfl⟩

@[simp] theorem Occurrence.var_prependHead (P : System X A m) (c : Constraint X A) (i : c.Index) :
    (Occurrence.prependHead P c i).var=c.scope i := rfl

@[simp] theorem Occurrence.var_prependTail (P : System X A m) (c : Constraint X A) (o : Occurrence P) :
    (Occurrence.prependTail P c o).var=o.var := rfl

def Occurrence.pushForward (parent : Y → X) (P : System Y (fun y => A (parent y)) m) (o : Occurrence P) :
    Occurrence (P.pushForward parent) := ⟨o.constraint,o.argument⟩

theorem Occurrence.pushForward_surjective (parent : Y → X) (P : System Y (fun y => A (parent y)) m) :
    Function.Surjective (Occurrence.pushForward parent P) := by
  rintro ⟨j,i⟩
  exact ⟨⟨j,i⟩,rfl⟩

@[simp] theorem Occurrence.var_pushForward (parent : Y → X) (P : System Y (fun y => A (parent y)) m)
    (o : Occurrence P) : (o.pushForward parent P).var=parent o.var := rfl

theorem Occurrence.prepend_injective_outside (P : System X A m) (c : Constraint X A) (J : Set X)
    (hc : ∀ i,c.scope i∈J)
    (hP : ∀ o o' : Occurrence P,o.var=o'.var → o.var∉J → o=o') :
    ∀ o o' : Occurrence (P.prepend c),o.var=o'.var → o.var∉J → o=o' := by
  intro o o' hvar hn
  rcases Occurrence.prepend_cases P c o with ⟨i,rfl⟩ | ⟨q,rfl⟩
  · exact (hn (hc i)).elim
  · rcases Occurrence.prepend_cases P c o' with ⟨i,rfl⟩ | ⟨q',rfl⟩
    · apply False.elim
      apply hn
      rw [hvar]
      exact hc i
    · have heq := hP q q' hvar hn
      cases heq
      rfl

end ImpDichotomy.CSP.Heterogeneous
