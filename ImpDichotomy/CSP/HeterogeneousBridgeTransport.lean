import ImpDichotomy.CSP.HeterogeneousBridgeRoutes

/-!
# Equal-variable transport of actual occurrence bridges

All transports are induced by equality of actual scope variables.  The
coordinate algebras, bridge relations, and path endpoint values move
together.  Occurrences at path endpoints are retained through every
actual path, including equality-only paths and unused ambient variables.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ}
    {w : ∀ x, (Fin k → A x) → A x}

def transportCongruence {x y : X} (e : x = y) (c : OperationCongruence (w x)) :
    OperationCongruence (w y) := cast (congrArg (fun z => OperationCongruence (w z)) e) c

def transportBridge {x y x' y' : X} (e : x = x') (f : y = y')
    (B : Set ((A x × A x) × (A y × A y))) : Set ((A x' × A x') × (A y' × A y')) :=
  {p | ((castValue e.symm p.1.1, castValue e.symm p.1.2),
    (castValue f.symm p.2.1, castValue f.symm p.2.2)) ∈ B}

theorem transportBridge_isBridge {x y x' y' : X} (e : x = x') (f : y = y')
    {c : OperationCongruence (w x)} {d : OperationCongruence (w y)}
    {B : Set ((A x × A x) × (A y × A y))} (hB : Relations.IsBridge c d B) :
    Relations.IsBridge (transportCongruence e c) (transportCongruence f d) (transportBridge e f B) := by
  cases e
  cases f
  exact hB

theorem transportCongruence_irreducible {x y : X} (e : x = y)
    {c : OperationCongruence (w x)} (hc : Relations.IsIrreducibleCongruence c) :
    Relations.IsIrreducibleCongruence (transportCongruence e c) := by cases e; exact hc

def OccurrenceAt (P : System X A m) (x : X) := {o : Occurrence P // o.var = x}

def OccurrenceAt.argument (P : System X A m) (j : Fin m) (i : (P.constraint j).Index) :
    OccurrenceAt P ((P.constraint j).scope i) := ⟨⟨j, i⟩, rfl⟩

def OccurrenceAt.retag {P : System X A m} {x y : X} (o : OccurrenceAt P x) (e : x = y) :
    OccurrenceAt P y := ⟨o.val, o.property.trans e⟩

def ConstraintPath.endingOccurrence {P : System X A m} :
    {x y : X} → ConstraintPath P x y → OccurrenceAt P x → OccurrenceAt P y
  | _, _, .nil _, o => o
  | _, _, .step j i i', _ => OccurrenceAt.argument P j i'
  | _, _, .transport e, o => o.retag e
  | _, _, .append p q, o => q.endingOccurrence (p.endingOccurrence o)

variable {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    (F : ForkData P w)

namespace ForkData

def congruenceAt {x : X} (o : OccurrenceAt P x) : OperationCongruence (w x) :=
  transportCongruence o.property (F.congruence o.val)

theorem irreducibleAt {x : X} (o : OccurrenceAt P x) :
    Relations.IsIrreducibleCongruence (F.congruenceAt o) :=
  transportCongruence_irreducible o.property (F.irreducible o.val)

structure AtRoute {x y : X} (p : OccurrenceAt P x) (q : OccurrenceAt P y) where
  path : ConstraintPath P x y
  bridge : Set ((A x × A x) × (A y × A y))
  isBridge : Relations.IsBridge (F.congruenceAt p) (F.congruenceAt q) bridge
  contains : path.relation ⊆ Relations.bridgeDiagonal bridge

variable {F}

def Route.at {p q : Occurrence P} (R : F.Route p q) {x y : X}
    (ep : p.var = x) (eq : q.var = y) : F.AtRoute ⟨p, ep⟩ ⟨q, eq⟩ where
  path := (ConstraintPath.transport (P := P) ep.symm).append
    (R.path.append (ConstraintPath.transport eq))
  bridge := transportBridge ep eq R.bridge
  isBridge := transportBridge_isBridge ep eq R.isBridge
  contains := by
    rintro ⟨a, b⟩ ⟨u, ha, v, huv, hb⟩
    have hav : castValue ep.symm a = u := ha
    have hbeq : castValue eq.symm b = v := by
      change castValue eq v = b at hb
      rw [← hb, castValue_symm_left]
    change ((castValue ep.symm a, castValue ep.symm a),
      (castValue eq.symm b, castValue eq.symm b)) ∈ R.bridge
    rw [hav, hbeq]
    exact R.contains (show (u, v) ∈ R.path.relation from huv)

variable (F) [∀ x, Finite (A x)]

theorem at_route_of_connected (hconnected : F.IsConnected) {x y : X}
    (p : OccurrenceAt P x) (q : OccurrenceAt P y) : Nonempty (F.AtRoute p q) := by
  obtain ⟨R⟩ := F.route_of_connected hconnected p.val q.val
  exact ⟨R.at p.property q.property⟩

end ForkData
end ImpDichotomy.CSP.Heterogeneous
