import ImpDichotomy.CSP.ConstraintFriendships
import ImpDichotomy.CSP.CrucialIncidence
import ImpDichotomy.CSP.PopulationStageConnectivity

/-!
# Actual crucial-stage incidence graphs in the cover population

Only variables occurring in actual constraint scopes are organisms at a
stage. Cruciality connects those variables by actual co-occurrence edges,
as proved from the concrete deletion witnesses. Unused declared variables
and nullary constraints are retained in the systems; neither creates a
spurious friendship edge. This supplies the stage-connectivity hypothesis
in the source-9.6 population application.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X : Type} {A : X → Type} {m r : ℕ}

def System.occurringVariables (P : System X A m) : Set X :=
  {x | ∃ j : Fin m,x∈(P.constraint j).scopeVariables}

theorem System.friends_path_of_incidence
    (P : System X A m) {j s : Fin m} (hpath : Relation.ReflTransGen P.SharesVariable j s) :
    ∀ x∈(P.constraint j).scopeVariables,∀ y∈(P.constraint s).scopeVariables,
      Relation.ReflTransGen P.Friends x y := by
  induction hpath with
  | refl =>
    intro x hx y hy
    exact .single (Or.inr ⟨j,hx,hy⟩)
  | @tail a b _ hab ih =>
    intro x hx y hy
    obtain ⟨i,i',hi⟩ := hab
    let z := (P.constraint a).scope i
    have hzA : z∈(P.constraint a).scopeVariables := ⟨i,rfl⟩
    have hzB : z∈(P.constraint b).scopeVariables := ⟨i',hi.symm⟩
    exact (ih x hx z hzA).tail (Or.inr ⟨b,hzB,hy⟩)

theorem System.IsCrucial.occurring_friends_connected
    {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
    {w : ∀ x,(Fin r → A x) → A x} {D : ∀ x,Set (A x)}
    (hcr : P.IsCrucial w D) {x y : X}
    (hx : x∈P.occurringVariables) (hy : y∈P.occurringVariables) :
    Relation.ReflTransGen P.Friends x y := by
  obtain ⟨j,hx⟩ := hx
  obtain ⟨s,hy⟩ := hy
  exact P.friends_path_of_incidence (hcr.incidence_connected j s) x hx y hy

/-- A sequence of actual crucial systems with overlapping occurring
variables has a connected all-time friendship graph. -/
theorem crucial_evolution_everFriends_connected
    {sizes : ℕ → ℕ} {carriers : ℕ → X → Type}
    (P : ∀ t,System X (carriers t) (sizes t))
    [∀ t j,DecidableEq ((P t).constraint j).Index]
    (w : ∀ t x,(Fin r → carriers t x) → carriers t x)
    (D : ∀ t x,Set (carriers t x)) (hcr : ∀ t,(P t).IsCrucial (w t) (D t))
    (hoverlap : ∀ t,((P t).occurringVariables ∩ (P (t+1)).occurringVariables).Nonempty)
    (happears : ∀ x,∃ t,x∈(P t).occurringVariables) :
    ∀ x y,Relation.ReflTransGen (Population.everFriend (fun t => (P t).Friends)) x y :=
  Population.everFriend_connected (fun t => (P t).occurringVariables) (fun t => (P t).Friends)
    (fun t _ hx _ hy => (hcr t).occurring_friends_connected hx hy) hoverlap
    (fun _ _ _ h => h.symm) happears

end ImpDichotomy.CSP.Heterogeneous
