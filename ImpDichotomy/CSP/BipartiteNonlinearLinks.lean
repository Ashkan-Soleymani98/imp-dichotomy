import ImpDichotomy.CSP.ReflexiveNonlinearLinks
import ImpDichotomy.CSP.CommonTermDomainPairs

/-!
# Source 8.9, absorbing and central cases

The actual shared-right pp relation doubles the original witnesses.
Its internal block contains the right variable and both independent old
internal tuples.  Source 8.7 constructs three genuine common-neighbor
steps in the reduced relation, followed by its final genuine edge.
Thus an actual ambient edge with reduced endpoints stays in the same
reduced bipartite component.  Reduced support is explicit here; in the
minimal-reduction application it follows from source 8.5.
-/

namespace ImpDichotomy.CSP.Relations

variable {D E : Type}

def PairLinked (R : Set (D × E)) (a : D) (b : E) : Prop :=
  ∃ c : D, Relation.ReflTransGen (fun x y => ∃ e, (x, e) ∈ R ∧ (y, e) ∈ R) a c ∧ (c, b) ∈ R

theorem PairLinked.mem_congruence {k : ℕ} {w : (Fin k → D) → D}
    {c : Algebra.OperationCongruence w} {a b : D}
    (h : PairLinked (congruencePairs c) a b) : c.setoid.r a b := by
  obtain ⟨last, hpath, hlast⟩ := h
  have hrel : c.setoid.r a last := by
    clear hlast
    induction hpath with
    | refl => exact c.setoid.refl _
    | @tail y z _ hyz ih =>
        obtain ⟨e, hye, hze⟩ := hyz
        exact c.setoid.trans ih (c.setoid.trans hye (c.setoid.symm hze))
  exact c.setoid.trans hrel hlast

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {D E F : Type} {k : ℕ}

def sharedRight (R : D → E → F → Prop) (a b : D) (z : E × F × F) : Prop :=
  R a z.1 z.2.1 ∧ R b z.1 z.2.2

def reducedProjection (R : D → E → F → Prop) (B : Set D) (C : Set E) (G : Set F) : Set (D × E) :=
  {p | p.1 ∈ B ∧ p.2 ∈ C ∧ ∃ t ∈ G, R p.1 p.2 t}

theorem sharedRight_closed
    {w : (Fin k → D) → D} {v : (Fin k → E) → E} {u : (Fin k → F) → F}
    {R : D → E → F → Prop}
    (hR : ∀ x y z, (∀ q, R (x q) (y q) (z q)) → R (w x) (v y) (u z)) :
    ∀ x y z, (∀ q, sharedRight R (x q) (y q) (z q)) →
      sharedRight R (w x) (w y)
        (Algebra.productOperation v (Algebra.productOperation u u) z) := by
  intro x y z hz
  exact ⟨hR x (fun q => (z q).1) (fun q => (z q).2.1) (fun q => (hz q).1),
    hR y (fun q => (z q).1) (fun q => (z q).2.2) (fun q => (hz q).2)⟩

theorem sharedRight_diagonal {R : D → E → F → Prop} {B : Set D} {C : Set E} {G : Set F}
    (hleft : ∀ a ∈ B, ∃ b ∈ C, ∃ t ∈ G, R a b t) (a : D) (ha : a ∈ B) :
    ∃ z ∈ C ×ˢ (G ×ˢ G), sharedRight R a a z := by
  obtain ⟨b, hb, t, ht, hR⟩ := hleft a ha
  exact ⟨(b, t, t), ⟨hb, ht, ht⟩, hR, hR⟩

theorem pairLinked_of_shared_three_step {R : D → E → F → Prop}
    {B : Set D} {C : Set E} {G : Set F} {a last : D} {b : E}
    (ha : a ∈ B) (hlast : last ∈ B) (hb : b ∈ C) (t : F) (ht : t ∈ G) (hRt : R last b t)
    (hpath : ∃ x ∈ B, ∃ y ∈ B, ∃ z₀ ∈ C ×ˢ (G ×ˢ G),
      ∃ z₁ ∈ C ×ˢ (G ×ˢ G), ∃ z₂ ∈ C ×ˢ (G ×ˢ G),
      sharedRight R a x z₀ ∧ sharedRight R x y z₁ ∧ sharedRight R y last z₂) :
    PairLinked (reducedProjection R B C G) a b := by
  obtain ⟨x, hx, y, hy, z₀, hz₀, z₁, hz₁, z₂, hz₂, h₀, h₁, h₂⟩ := hpath
  have hax : ∃ e, (a, e) ∈ reducedProjection R B C G ∧ (x, e) ∈ reducedProjection R B C G :=
    ⟨z₀.1, ⟨ha, hz₀.1, z₀.2.1, hz₀.2.1, h₀.1⟩, ⟨hx, hz₀.1, z₀.2.2, hz₀.2.2, h₀.2⟩⟩
  have hxy : ∃ e, (x, e) ∈ reducedProjection R B C G ∧ (y, e) ∈ reducedProjection R B C G :=
    ⟨z₁.1, ⟨hx, hz₁.1, z₁.2.1, hz₁.2.1, h₁.1⟩, ⟨hy, hz₁.1, z₁.2.2, hz₁.2.2, h₁.2⟩⟩
  have hyl : ∃ e, (y, e) ∈ reducedProjection R B C G ∧ (last, e) ∈ reducedProjection R B C G :=
    ⟨z₂.1, ⟨hy, hz₂.1, z₂.2.1, hz₂.2.1, h₂.1⟩, ⟨hlast, hz₂.1, z₂.2.2, hz₂.2.2, h₂.2⟩⟩
  exact ⟨last, ((Relation.ReflTransGen.single hax).tail hxy).tail hyl, hlast, hb, t, ht, hRt⟩

theorem binaryAbsorbing_pairLinked
    {w : (Fin k → D) → D} {v : (Fin k → E) → E} {u : (Fin k → F) → F}
    (hw : IsIdempotent w) {B : Set D} (hB : IsSubuniverse w B)
    {C : Set E} (hC : IsSubuniverse v C) {G : Set F} (hG : IsSubuniverse u G)
    (term : AlgebraTerm k (Fin 2))
    (htC : AbsorbsWith v Set.univ C term) (htG : AbsorbsWith u Set.univ G term)
    {R : D → E → F → Prop}
    (hR : ∀ x y z, (∀ q, R (x q) (y q) (z q)) → R (w x) (v y) (u z))
    (hleft : ∀ a ∈ B, ∃ b ∈ C, ∃ t ∈ G, R a b t)
    {a : D} {b : E} (ha : a ∈ B) (hb : b ∈ C)
    (hright : ∃ last ∈ B, ∃ t ∈ G, R last b t) (hab : ∃ t, R a b t) :
    PairLinked (reducedProjection R B C G) a b := by
  obtain ⟨last, hlast, t, ht, hlastR⟩ := hright
  obtain ⟨ambient, hambient⟩ := hab
  have hGG := binaryAbsorbs_pair_with_term hG hG term htG htG
  have hCGG := binaryAbsorbs_pair_with_term hC hGG.closed term htC (absorbsWith_pair term htG htG)
  apply pairLinked_of_shared_three_step ha hlast hb t ht hlastR
  exact reflexive_binaryAbsorbing_three_step hw hB (sharedRight_closed hR) hCGG ha hlast
    (sharedRight_diagonal hleft a ha) (sharedRight_diagonal hleft last hlast)
    ⟨(b, ambient, t), hambient, hlastR⟩

theorem central_pairLinked [Finite E] [Finite F]
    {w : (Fin k → D) → D} {v : (Fin k → E) → E} {u : (Fin k → F) → F}
    (hw : IsIdempotent w) (hk : 2 ≤ k) {B : Set D} (hB : IsSubuniverse w B)
    {C : Set E} (hC : IsCenter v C) {G : Set F} (hG : IsCenter u G)
    {R : D → E → F → Prop}
    (hR : ∀ x y z, (∀ q, R (x q) (y q) (z q)) → R (w x) (v y) (u z))
    (hleft : ∀ a ∈ B, ∃ b ∈ C, ∃ t ∈ G, R a b t)
    {a : D} {b : E} (ha : a ∈ B) (hb : b ∈ C)
    (hright : ∃ last ∈ B, ∃ t ∈ G, R last b t) (hab : ∃ t, R a b t) :
    PairLinked (reducedProjection R B C G) a b := by
  obtain ⟨last, hlast, t, ht, hlastR⟩ := hright
  obtain ⟨ambient, hambient⟩ := hab
  obtain ⟨c, hc, g, hg, _⟩ := hleft a ha
  have hGne : G.Nonempty := ⟨g, hg⟩
  have hGG := hG.pair_of_nonempty hG hGne hGne
  have hCGG := hC.pair_of_nonempty hGG ⟨c, hc⟩ ⟨(g, g), hg, hg⟩
  apply pairLinked_of_shared_three_step ha hlast hb t ht hlastR
  exact reflexive_central_three_step hw hk hB (sharedRight_closed hR) hCGG ha hlast
    (sharedRight_diagonal hleft a ha) (sharedRight_diagonal hleft last hlast)
    ⟨(b, ambient, t), hambient, hlastR⟩

end ImpDichotomy.CSP.AlgebraicReductions
