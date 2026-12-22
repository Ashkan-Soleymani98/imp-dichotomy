import ImpDichotomy.CSP.ThreeSectionHulls
import ImpDichotomy.CSP.FiniteArityTerms

/-!
# Actual operation and coordinate-map semantics on three-coordinate sections

Idempotence fixes every omitted coordinate, so original compatibility
passes to the literal section. A coordinate map carries one section to
another when the displayed omitted values agree. This is an equality
of actual renamed tuples, not a commutation law for the operation.
-/

namespace ImpDichotomy.CSP.Relations.CoordinateBlocks

open Algebra

variable {I : Type} [DecidableEq I] {A B : I → Type} {k : ℕ}

theorem threeSectionEmbed_operation
    (w : ∀ q,(Fin k → A q) → A q) (hw : ∀ q,IsIdempotent (w q))
    (e : Fin 3 → I) (he : Function.Injective e) (base : ∀ q,A q)
    (rows : Fin k → ∀ r,A (e r)) :
    threeSectionEmbed e base (productOperation (fun r => w (e r)) rows)=
      productOperation w (fun p => threeSectionEmbed e base (rows p)) := by
  funext q
  by_cases hq : ∃ r,e r=q
  · obtain ⟨r,rfl⟩ := hq
    rw [threeSectionEmbed_selected e he]
    change w (e r) (fun p => rows p r)=
      w (e r) (fun p => threeSectionEmbed e base (rows p) (e r))
    congr 1
    funext p
    exact (threeSectionEmbed_selected e he base (rows p) r).symm
  · have houtside : ∀ r,q≠e r := by intro r h; exact hq ⟨r,h.symm⟩
    rw [threeSectionEmbed_outside e base _ q houtside]
    change base q=w q (fun p => threeSectionEmbed e base (rows p) q)
    have hargs : (fun p => threeSectionEmbed e base (rows p) q)=fun _ => base q :=
      funext (fun p => threeSectionEmbed_outside e base (rows p) q houtside)
    rw [hargs,hw q]

theorem rawThreeSection_closed
    (w : ∀ q,(Fin k → A q) → A q) {R : Set (∀ q,A q)}
    (hR : IsSubuniverse (productOperation w) R) (hw : ∀ q,IsIdempotent (w q))
    (e : Fin 3 → I) (he : Function.Injective e) (base : ∀ q,A q) :
    IsSubuniverse (productOperation (fun r => w (e r))) (rawThreeSection R base e) := by
  intro rows hrows
  change threeSectionEmbed e base (productOperation (fun r => w (e r)) rows)∈R
  rw [threeSectionEmbed_operation w hw e he]
  exact hR (fun p => threeSectionEmbed e base (rows p)) hrows

theorem mapCoordinates_threeSectionEmbed
    (Ω : ∀ q,A q → B q) (e : Fin 3 → I) (he : Function.Injective e)
    (a : ∀ q,A q) (b : ∀ q,B q)
    (houtside : ∀ q,(∀ r,q≠e r) → Ω q (a q)=b q) (row : ∀ r,A (e r)) :
    mapCoordinates Ω (threeSectionEmbed e a row)=
      threeSectionEmbed e b (fun r => Ω (e r) (row r)) := by
  funext q
  by_cases hq : ∃ r,e r=q
  · obtain ⟨r,rfl⟩ := hq
    change Ω (e r) (threeSectionEmbed e a row (e r))=
      threeSectionEmbed e b (fun r => Ω (e r) (row r)) (e r)
    rw [threeSectionEmbed_selected e he,threeSectionEmbed_selected e he]
  · have hq' : ∀ r,q≠e r := by intro r h; exact hq ⟨r,h.symm⟩
    change Ω q (threeSectionEmbed e a row q)=threeSectionEmbed e b _ q
    rw [threeSectionEmbed_outside e a _ q hq',threeSectionEmbed_outside e b _ q hq']
    exact houtside q hq'

theorem map_rawThreeSection
    (Ω : ∀ q,A q → B q) {R : Set (∀ q,A q)} {S : Set (∀ q,B q)}
    (hΩ : ∀ a∈R,mapCoordinates Ω a∈S)
    (e : Fin 3 → I) (he : Function.Injective e) (a : ∀ q,A q) (b : ∀ q,B q)
    (houtside : ∀ q,(∀ r,q≠e r) → Ω q (a q)=b q)
    (row : ∀ r,A (e r)) (hrow : row∈rawThreeSection R a e) :
    mapCoordinates (fun r => Ω (e r)) row∈rawThreeSection S b e := by
  have h := hΩ (threeSectionEmbed e a row) hrow
  rw [mapCoordinates_threeSectionEmbed Ω e he a b houtside] at h
  exact h

end ImpDichotomy.CSP.Relations.CoordinateBlocks
