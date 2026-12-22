import ImpDichotomy.CSP.NativePathSystems
import ImpDichotomy.CSP.NativeConstraintPrefixes
import ImpDichotomy.CSP.OccurrenceIdentifications

/-! # Repeated variables in actual copied path systems are junctions -/

namespace ImpDichotomy.CSP.ConstraintPath.Native

open Algebra ScopedInstance Heterogeneous

variable {X D : Type} [Fintype D] [DecidableEq X] [DecidableEq D] {Γ : Language D}
    {P : Instance Γ X} {r : ℕ} {w : (Fin r → D) → D}
    (A : ClosedDomains (X := X) w) (hw : Preserves Γ w)

noncomputable abbrev tailSystem {x z y : X} (link : ConstraintLink P x z) (rest : ConstraintPath P z y) :=
  Heterogeneous.System.pushForward (A := Carrier A hw (.cons link rest)) Sum.inr (system A hw rest)

noncomputable def headOccurrence {x z y : X} (link : ConstraintLink P x z) (rest : ConstraintPath P z y)
    (i : Fin (Γ.arity link.constraint.symbol)) : Occurrence (system A hw (.cons link rest)) :=
  Occurrence.prependHead ((tailSystem A hw link rest).prepend (glue A hw link rest)) (head A hw link rest) i

noncomputable def glueOccurrence {x z y : X} (link : ConstraintLink P x z) (rest : ConstraintPath P z y)
    (i : Fin 2) : Occurrence (system A hw (.cons link rest)) :=
  Occurrence.prependTail ((tailSystem A hw link rest).prepend (glue A hw link rest)) (head A hw link rest)
    (Occurrence.prependHead (tailSystem A hw link rest) (glue A hw link rest) i)

noncomputable def tailOccurrence {x z y : X} (link : ConstraintLink P x z) (rest : ConstraintPath P z y)
    (o : Occurrence (system A hw rest)) : Occurrence (system A hw (.cons link rest)) :=
  Occurrence.prependTail ((tailSystem A hw link rest).prepend (glue A hw link rest)) (head A hw link rest)
    (Occurrence.prependTail (tailSystem A hw link rest) (glue A hw link rest)
      (Occurrence.pushForward (A := Carrier A hw (.cons link rest)) Sum.inr (system A hw rest) o))

theorem occurrence_cases {x z y : X} (link : ConstraintLink P x z) (rest : ConstraintPath P z y)
    (o : Occurrence (system A hw (.cons link rest))) :
    (∃ i,o=headOccurrence A hw link rest i) ∨ (∃ i,o=glueOccurrence A hw link rest i) ∨
      ∃ q,o=tailOccurrence A hw link rest q := by
  let Q := tailSystem A hw link rest
  let Q' := Q.prepend (glue A hw link rest)
  rcases Occurrence.prepend_cases Q' (head A hw link rest) o with ⟨i,rfl⟩ | ⟨q,rfl⟩
  · exact Or.inl ⟨i,rfl⟩
  · rcases Occurrence.prepend_cases Q (glue A hw link rest) q with ⟨i,rfl⟩ | ⟨q',rfl⟩
    · exact Or.inr (Or.inl ⟨i,rfl⟩)
    · obtain ⟨t,rfl⟩ := Occurrence.pushForward_surjective
        (A := Carrier A hw (.cons link rest)) Sum.inr (system A hw rest) q'
      exact Or.inr (Or.inr ⟨t,rfl⟩)

@[simp] theorem var_headOccurrence {x z y : X} (link : ConstraintLink P x z) (rest : ConstraintPath P z y)
    (i : Fin (Γ.arity link.constraint.symbol)) : (headOccurrence A hw link rest i).var=Sum.inl i := rfl

@[simp] theorem var_glueOccurrence {x z y : X} (link : ConstraintLink P x z) (rest : ConstraintPath P z y)
    (i : Fin 2) : (glueOccurrence A hw link rest i).var=
      ![Sum.inl link.last,Sum.inr (presentation A hw rest).first] i := rfl

@[simp] theorem var_tailOccurrence {x z y : X} (link : ConstraintLink P x z) (rest : ConstraintPath P z y)
    (o : Occurrence (system A hw rest)) : (tailOccurrence A hw link rest o).var=Sum.inr o.var := rfl

theorem glueOccurrence_junction {x z y : X} (link : ConstraintLink P x z) (rest : ConstraintPath P z y)
    (i : Fin 2) : (glueOccurrence A hw link rest i).var∈(ConstraintPath.cons link rest).junctions A hw := by
  fin_cases i
  · exact Or.inr rfl
  · exact rest.first_mem_junctions A hw

theorem occurrence_injective_outside {x y : X} (path : ConstraintPath P x y) :
    ∀ o o' : Occurrence (system A hw path),o.var=o'.var → o.var∉path.junctions A hw → o=o' := by
  induction path with
  | nil x => intro o; exact Fin.elim0 o.constraint
  | cons link rest ih =>
    intro o o' hvar hn
    rcases occurrence_cases A hw link rest o with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨q,rfl⟩
    · rcases occurrence_cases A hw link rest o' with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨q',rfl⟩
      · have hij : i=j := Sum.inl.inj hvar
        cases hij
        rfl
      · apply False.elim
        apply hn
        rw [hvar]
        exact glueOccurrence_junction A hw link rest j
      · exact (Sum.noConfusion hvar)
    · exact (hn (glueOccurrence_junction A hw link rest i)).elim
    · rcases occurrence_cases A hw link rest o' with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨q',rfl⟩
      · exact (Sum.noConfusion hvar)
      · apply False.elim
        apply hn
        rw [hvar]
        exact glueOccurrence_junction A hw link rest j
      · have heq := ih q q' (Sum.inr.inj hvar) hn
        cases heq
        rfl

theorem repeated_junction {x y : X} (path : ConstraintPath P x y)
    (i : (presentation A hw path).Index) (h : (system A hw path).RepeatedVariable i) :
    i∈path.junctions A hw := by
  obtain ⟨o,o',ho,ho',hne⟩ := h
  by_contra hn
  exact hne (occurrence_injective_outside A hw path o o' (ho.trans ho'.symm) (by simpa only [ho] using hn))

theorem closing_scope_junction {x : X} (path : ConstraintPath P x x)
    (i : (closingEquality A hw path).Index) : (closingEquality A hw path).scope i∈path.junctions A hw := by
  change Fin 2 at i
  fin_cases i
  · exact path.first_mem_junctions A hw
  · exact path.last_mem_junctions A hw

theorem closed_repeated_junction {x : X} (path : ConstraintPath P x x)
    (i : (presentation A hw path).Index) (h : (closedSystem A hw path).RepeatedVariable i) :
    i∈path.junctions A hw := by
  obtain ⟨o,o',ho,ho',hne⟩ := h
  by_contra hn
  apply hne
  exact Occurrence.prepend_injective_outside (system A hw path) (closingEquality A hw path)
    (path.junctions A hw) (closing_scope_junction A hw path) (occurrence_injective_outside A hw path)
    o o' (ho.trans ho'.symm) (by simpa only [ho] using hn)

end ImpDichotomy.CSP.ConstraintPath.Native
