import ImpDichotomy.CSP.HeterogeneousIncidences
import ImpDichotomy.CSP.AdjacentCongruences

/-!
# Actual bridge routes through the connected constraint graph

The graph vertices are original indexed constraints.  An edge records
adjacent coordinate congruences at an equal actual scope variable.  Its
identity transport and the within-constraint tuple projections concatenate
to an actual constraint path whose support is contained in a constructed
bridge diagonal.  No global bridge or linked-pair lifting is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ} {P : System X A m}
    [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)
    [∀ x, Finite (A x)]

namespace ForkData

structure Route (p q : Occurrence P) where
  path : ConstraintPath P p.var q.var
  bridge : Set ((A p.var × A p.var) × (A q.var × A q.var))
  isBridge : Relations.IsBridge (F.congruence p) (F.congruence q) bridge
  contains : path.relation ⊆ Relations.bridgeDiagonal bridge

variable {F}

def Route.append {p q r : Occurrence P} (R : F.Route p q) (S : F.Route q r) : F.Route p r where
  path := R.path.append S.path
  bridge := relationCompose R.bridge S.bridge
  isBridge := R.isBridge.compose S.isBridge (F.irreducible q)
  contains := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    exact ⟨(b, b), R.contains (show (a, b) ∈ R.path.relation from hab),
      S.contains (show (b, c) ∈ S.path.relation from hbc)⟩

variable (F)

theorem within_route (j : Fin m) (i i' : (P.constraint j).Index) :
    Nonempty (F.Route ⟨j, i⟩ ⟨j, i'⟩) := by
  obtain ⟨B, hB, hcontains⟩ := F.within_constraint_bridge j i i'
  exact ⟨⟨.step j i i', B, hB, hcontains⟩⟩

structure AdjacencyWitness (p q : Occurrence P) where
  same_var : p.var = q.var
  bridge : Set ((A p.var × A p.var) × (A q.var × A q.var))
  isBridge : Relations.IsBridge (F.congruence p) (F.congruence q) bridge
  reflexive : ∀ a : A p.var,
    ((a, a), (castValue same_var a, castValue same_var a)) ∈ bridge

variable {F}

def AdjacencyWitness.route {p q : Occurrence P} (H : F.AdjacencyWitness p q) : F.Route p q where
  path := .transport H.same_var
  bridge := H.bridge
  isBridge := H.isBridge
  contains := by
    rintro ⟨a, b⟩ hab
    change castValue H.same_var a = b at hab
    rw [← hab]
    exact H.reflexive a

def AdjacencyWitness.symm {p q : Occurrence P} (H : F.AdjacencyWitness p q) :
    F.AdjacencyWitness q p where
  same_var := H.same_var.symm
  bridge := flipRelation H.bridge
  isBridge := H.isBridge.flip
  reflexive := by
    intro a
    have hr := H.reflexive (castValue H.same_var.symm a)
    simpa only [castValue_symm_right] using hr

variable (F)

def Adjacent (p q : Occurrence P) : Prop := Nonempty (F.AdjacencyWitness p q)

omit [∀ x, Finite (A x)] in
theorem adjacent_refl (p : Occurrence P) : F.Adjacent p p :=
  ⟨⟨rfl, Relations.selfBridge (F.congruence p),
    Relations.selfBridge_isBridge _ (F.irreducible p).proper,
    Relations.selfBridge_reflexive _⟩⟩

omit [∀ x, Finite (A x)] in
theorem Adjacent.symm {p q : Occurrence P} (h : F.Adjacent p q) : F.Adjacent q p := by
  obtain ⟨H⟩ := h
  exact ⟨H.symm⟩

def ConstraintAdjacent (j l : Fin m) : Prop :=
  ∃ i : (P.constraint j).Index, ∃ i' : (P.constraint l).Index,
    F.Adjacent ⟨j, i⟩ ⟨l, i'⟩

def IsConnected : Prop :=
  ∀ j l : Fin m, Relation.ReflTransGen F.ConstraintAdjacent j l

theorem route_of_constraint_connection {j l : Fin m}
    (h : Relation.ReflTransGen F.ConstraintAdjacent j l) :
    ∀ i : (P.constraint j).Index, ∀ i' : (P.constraint l).Index,
      Nonempty (F.Route ⟨j, i⟩ ⟨l, i'⟩) := by
  induction h with
  | refl => exact F.within_route _
  | tail hpath hedge ih =>
    intro i i'
    obtain ⟨middle, next, ⟨H⟩⟩ := hedge
    obtain ⟨R⟩ := ih i middle
    obtain ⟨S⟩ := F.within_route _ next i'
    exact ⟨(R.append H.route).append S⟩

theorem route_of_connected (h : F.IsConnected) (p q : Occurrence P) : Nonempty (F.Route p q) :=
  F.route_of_constraint_connection (h p.constraint q.constraint) p.argument q.argument

end ForkData
end ImpDichotomy.CSP.Heterogeneous
