import ImpDichotomy.CSP.ConstraintForkSemantics

/-!
# Connected bridge data under actual parent identification

Critical rectangular table data and bridge witnesses retain their actual
finite argument indices when copied variables are identified with their
parents.  Equality transports are proved explicitly.  This preserves
bridge connectedness, independently of the distinct incidence notion.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X Y : Type} {A : X → Type} {m l k : ℕ}

theorem castValue_comp (parent : Y → X) {y y' : Y} (e : y = y') (a : A (parent y)) :
    castValue (A := A) (congrArg parent e) a = castValue (A := fun z => A (parent z)) e a := by
  cases e
  rfl

theorem castValue_trans {x y z : X} (e : x = y) (f : y = z) (a : A x) :
    castValue (e.trans f) a = castValue f (castValue e a) := by
  cases e
  cases f
  rfl

theorem transportCongruence_symm_left {w : ∀ x, (Fin k → A x) → A x}
    {x y : X} (e : x = y) (c : OperationCongruence (w x)) :
    transportCongruence e.symm (transportCongruence e c) = c := by cases e; rfl

namespace ForkData

variable {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)

/-- A bridge between common-variable congruence transports is an actual
adjacency witness between the original occurrences. -/
theorem adjacent_of_common_bridge {x : X} (p q : OccurrenceAt P x)
    {B : Set ((A x × A x) × (A x × A x))}
    (hB : Relations.IsBridge (F.congruenceAt p) (F.congruenceAt q) B)
    (href : Relations.BridgeReflexive B) : F.Adjacent p.val q.val := by
  refine ⟨{
    same_var := p.property.trans q.property.symm
    bridge := transportBridge p.property.symm q.property.symm B
    isBridge := ?_
    reflexive := ?_
  }⟩
  · have ht := transportBridge_isBridge p.property.symm q.property.symm hB
    simpa only [congruenceAt, transportCongruence_symm_left] using ht
  · intro a
    change ((castValue p.property a, castValue p.property a),
      (castValue q.property (castValue (p.property.trans q.property.symm) a),
        castValue q.property (castValue (p.property.trans q.property.symm) a))) ∈ B
    have heval : castValue q.property (castValue (p.property.trans q.property.symm) a) =
        castValue p.property a := by
      rw [castValue_trans p.property q.property.symm a, castValue_symm_right]
    rw [heval]
    exact href (castValue p.property a)

end ForkData

variable {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}
    [∀ j : Fin l, DecidableEq (Q.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x}

namespace ForkData

def pushForward (G : ForkData Q (fun y => w (parent y))) : ForkData (Q.pushForward parent) w where
  critical := G.critical
  subdirect := G.subdirect
  rectangular := G.rectangular

namespace AdjacencyWitness

def pushForward {G : ForkData Q (fun y => w (parent y))} {p q : Occurrence Q}
    (H : G.AdjacencyWitness p q) :
    G.pushForward.AdjacencyWitness ⟨p.constraint, p.argument⟩ ⟨q.constraint, q.argument⟩ where
  same_var := congrArg parent H.same_var
  bridge := H.bridge
  isBridge := H.isBridge
  reflexive := by
    intro a
    simpa only [castValue_comp] using H.reflexive a

end AdjacencyWitness

/-- Every original adjacency edge, and hence every actual finite bridge
route, survives parent identification. -/
theorem connected_pushForward (G : ForkData Q (fun y => w (parent y)))
    (hconnected : G.IsConnected) : G.pushForward.IsConnected := by
  intro j r
  induction hconnected j r with
  | refl => exact .refl
  | tail hpath hedge ih =>
      obtain ⟨i, i', ⟨H⟩⟩ := hedge
      exact ih.tail ⟨i, i', ⟨H.pushForward⟩⟩

end ForkData
end ImpDichotomy.CSP.Heterogeneous
