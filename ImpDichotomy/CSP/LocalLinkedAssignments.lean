import ImpDichotomy.CSP.LinkedComponentDomains
import ImpDichotomy.CSP.BinaryReducedRepairs
import ImpDichotomy.CSP.CoordinateLinkedPaths

/-!
# Local linked rows and repair from a common pinned value

A coordinate extension by the actual linked congruence need not be an
original relation row. Nevertheless each pair of its coordinates is
linked by an actual path: pass from the extended coordinate to its
concrete original-row witness, then through that row. Such local linked
rows compose along every actual incidence path. Two locally linked
assignments agreeing at one endpoint therefore have linked values at
every variable reachable from that endpoint. This is the precise path
observation used in source 9.13, lines 2280--81.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m : ℕ} {P : System X A m}

def System.LocallyLinkedAssignment (P : System X A m) (a : ∀ x,A x) : Prop :=
  ∀ j,∀ i i' : (P.constraint j).Index,
    (a ((P.constraint j).scope i),a ((P.constraint j).scope i'))∈
      P.LinkedPairs ((P.constraint j).scope i) ((P.constraint j).scope i')

theorem System.locallyLinkedAssignment_of_solution
    {a : ∀ x,A x} (ha : a∈P.Solutions) : P.LocallyLinkedAssignment a :=
  fun j i i' => ⟨.step j i i',(ConstraintPath.step j i i').supports_solution ha⟩

theorem ConstraintPath.linkedPairs_of_locallyLinkedAssignment
    {a : ∀ x,A x} (ha : P.LocallyLinkedAssignment a) {x y : X} (path : ConstraintPath P x y) :
    (a x,a y)∈P.LinkedPairs x y := by
  induction path with
  | nil x => exact P.linkedPairs_refl x _
  | transport e => exact ⟨.transport e,castValue_assignment e a⟩
  | step j i i' => exact ha j i i'
  | append p q ihp ihq => exact P.linkedPairs_trans ihp ihq

theorem ConstraintPath.crossAssignment_linked_of_anchor
    {a b : ∀ x,A x} (ha : P.LocallyLinkedAssignment a) (hb : P.LocallyLinkedAssignment b)
    {x y : X} (path : ConstraintPath P x y) (hpin : a x=b x) :
    (a y,b y)∈P.LinkedPairs y y := by
  have hleft := path.reverse.linkedPairs_of_locallyLinkedAssignment ha
  have hright := path.linkedPairs_of_locallyLinkedAssignment hb
  rw [hpin] at hleft
  exact P.linkedPairs_trans hleft hright

theorem coordinateExtension_row_locally_linked
    (j : Fin m) [DecidableEq (P.constraint j).Index]
    (hinj : Function.Injective (P.constraint j).scope) (i : (P.constraint j).Index)
    (δ : Set (A ((P.constraint j).scope i) × A ((P.constraint j).scope i)))
    (hδ : δ⊆P.LinkedPairs ((P.constraint j).scope i) ((P.constraint j).scope i))
    (row : ∀ q,A ((P.constraint j).scope q))
    (hrow : row∈coordinateExtension (P.constraint j).relation i δ) :
    ∀ q q',(row q,row q')∈P.LinkedPairs ((P.constraint j).scope q) ((P.constraint j).scope q') := by
  classical
  obtain ⟨b,hmem,hpair⟩ := hrow
  let t := Function.update row i b
  have hside (q : (P.constraint j).Index) :
      (row q,t q)∈P.LinkedPairs ((P.constraint j).scope q) ((P.constraint j).scope q) := by
    by_cases hq : q=i
    · subst q
      simpa only [t,Function.update_self] using hδ hpair
    · simpa only [t,Function.update_of_ne hq] using P.linkedPairs_refl ((P.constraint j).scope q) (row q)
  intro q q'
  have hmiddle : (t q,t q')∈P.LinkedPairs ((P.constraint j).scope q) ((P.constraint j).scope q') :=
    ⟨.step j q q',t,hmem,(P.constraint j).coherentTuple_of_scope_injective hinj t,rfl,rfl⟩
  exact P.linkedPairs_trans ((P.linkedPairs_trans (hside q)) hmiddle) (P.linkedPairs_symm (hside q'))

end ImpDichotomy.CSP.Heterogeneous
