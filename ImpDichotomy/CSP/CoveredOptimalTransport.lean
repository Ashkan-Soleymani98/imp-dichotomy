import ImpDichotomy.CSP.CoveredGlobalBridges
import ImpDichotomy.CSP.LinkedComponentDomains

/-!
# Optimal diagonals along actual covered-component paths

The source-9.13 Case 2 bridge composition at lines 2322--25 uses source
8.22's stronger, fully covered path statement. Here the necessary Case 2
witness is explicit: an actual linked pair outside an original coordinate
fork. The proved 8.22 construction yields both endpoint bridges. Their
composition with an actual optimal bridge at the intermediate variable
is reflexive, by an actual closed route and cycle consistency. Hence it
is contained in the actual optimal diagonal at the starting variable.

Corollaries apply to two actual solutions of the fully covered component,
using either a shared variable value (Case 2A) or an actual intermediate
optimal-diagonal pair (Case 2B). No bridge, diagonal-transport, or path
support principle is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m r : ℕ} {P : System X A m}
  [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin r → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem optimal_diagonal_of_covered_links
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hw : ∀ x,IsWeakNearUnanimity (w x)) (hr : 2≤r)
    {z₀ : X} (p₀ : OccurrenceAt P z₀) {a₀ b₀ : A z₀}
    (hcase : (a₀,b₀)∈P.LinkedPairs z₀ z₀) (hout : ¬(F.congruenceAt p₀).setoid.r a₀ b₀)
    {x z : X} (p : OccurrenceAt P x) (q : OccurrenceAt P z)
    {O : Set ((A x × A x) × (A x × A x))} (hO : IsOptimalBridge (F.congruenceAt p) O)
    {U : Set ((A z × A z) × (A z × A z))} (hU : IsOptimalBridge (F.congruenceAt q) U)
    {a b : A x} {c d : A z}
    (hac : (a,c)∈F.coveredSystem.LinkedPairs x z)
    (hcd : ((c,c),(d,d))∈U)
    (hdb : (d,b)∈F.coveredSystem.LinkedPairs z x) : ((a,a),(b,b))∈O := by
  obtain ⟨R,hR,hRcontains⟩ := F.global_cover_bridge_of_linked_witness
    hcycle hconnected hw hr p₀ hcase hout p q
  obtain ⟨S,hS,hScontains⟩ := F.global_cover_bridge_of_linked_witness
    hcycle hconnected hw hr p₀ hcase hout q p
  let T := relationCompose (relationCompose R U) S
  have hT : IsBridge (F.congruenceAt p) (F.congruenceAt p) T :=
    (hR.compose hU.bridge (F.irreducibleAt q)).compose hS (F.irreducibleAt q)
  have href : BridgeReflexive T := by
    intro v
    obtain ⟨route⟩ := F.at_route_of_connected hconnected p q
    let path := route.path.withRelations F.constraintCover
    obtain ⟨u,hvu,huv⟩ := F.coveredSystem_cycle hcycle x v (path.append path.reverse)
    have hRvu : ((v,v),(u,u))∈R := hRcontains (show (v,u)∈F.coveredSystem.LinkedPairs x z from ⟨path,hvu⟩)
    have hSuv : ((u,u),(v,v))∈S := hScontains (show (u,v)∈F.coveredSystem.LinkedPairs z x from ⟨path.reverse,huv⟩)
    exact ⟨(u,u),⟨(u,u),hRvu,hU.reflexive u⟩,hSuv⟩
  change (a,b)∈bridgeDiagonal O
  apply hO.contains_reflexive_diagonal (F.irreducibleAt p) hT href
  exact ⟨(d,d),⟨(c,c),hRcontains hac,hcd⟩,hScontains hdb⟩

theorem optimal_diagonal_of_covered_solutions
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hw : ∀ x,IsWeakNearUnanimity (w x)) (hr : 2≤r)
    {z₀ : X} (p₀ : OccurrenceAt P z₀) {a₀ b₀ : A z₀}
    (hcase : (a₀,b₀)∈P.LinkedPairs z₀ z₀) (hout : ¬(F.congruenceAt p₀).setoid.r a₀ b₀)
    {x z : X} (p : OccurrenceAt P x) (q : OccurrenceAt P z)
    {O : Set ((A x × A x) × (A x × A x))} (hO : IsOptimalBridge (F.congruenceAt p) O)
    {U : Set ((A z × A z) × (A z × A z))} (hU : IsOptimalBridge (F.congruenceAt q) U)
    (α β : ∀ y,A y) (hα : α∈F.coveredSystem.Solutions) (hβ : β∈F.coveredSystem.Solutions)
    (hz : ((α z,α z),(β z,β z))∈U) : ((α x,α x),(β x,β x))∈O := by
  obtain ⟨route⟩ := F.at_route_of_connected hconnected p q
  let path := route.path.withRelations F.constraintCover
  exact F.optimal_diagonal_of_covered_links hcycle hconnected hw hr p₀ hcase hout p q hO hU
    ⟨path,path.supports_solution hα⟩ hz ⟨path.reverse,path.reverse.supports_solution hβ⟩

theorem optimal_diagonal_of_covered_solutions_agree
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hw : ∀ x,IsWeakNearUnanimity (w x)) (hr : 2≤r)
    {z₀ : X} (p₀ : OccurrenceAt P z₀) {a₀ b₀ : A z₀}
    (hcase : (a₀,b₀)∈P.LinkedPairs z₀ z₀) (hout : ¬(F.congruenceAt p₀).setoid.r a₀ b₀)
    {x z : X} (p : OccurrenceAt P x) (q : OccurrenceAt P z)
    {O : Set ((A x × A x) × (A x × A x))} (hO : IsOptimalBridge (F.congruenceAt p) O)
    (α β : ∀ y,A y) (hα : α∈F.coveredSystem.Solutions) (hβ : β∈F.coveredSystem.Solutions)
    (hz : α z=β z) : ((α x,α x),(β x,β x))∈O := by
  obtain ⟨U,hU⟩ := exists_optimal_bridge (F.congruenceAt q) (F.irreducibleAt q).proper
  apply F.optimal_diagonal_of_covered_solutions hcycle hconnected hw hr p₀ hcase hout p q hO hU α β hα hβ
  rw [hz]
  exact hU.reflexive _

end ImpDichotomy.CSP.Heterogeneous.ForkData
