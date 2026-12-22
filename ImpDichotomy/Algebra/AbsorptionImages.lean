import ImpDichotomy.Algebra.MinimalAbsorption
import ImpDichotomy.Algebra.Homomorphisms

/-!
# Images and powers of absorbers

Absorption commutes with homomorphic images and with powers. These facts
justify the absorbing coordinate projections used in the cyclic-term proof.
-/

namespace ImpDichotomy.Algebra

variable {D E X : Type} {k : ℕ}

theorem OperationHom.absorbs_image
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) {A B : Set D} (hB : Absorbs tD A B) :
    Absorbs tE (h '' A) (h '' B) := by
  classical
  obtain ⟨n, hn, term, hterm⟩ := hB.witness
  refine ⟨Set.image_mono hB.subset, h.image_isSubuniverse hB.ambient_closed,
    h.image_isSubuniverse hB.closed, n, hn, term, ?_⟩
  intro b hb j hj
  have hex (i : Fin n) : ∃ a ∈ A, h a = b i ∧ (i ≠ j → a ∈ B) := by
    by_cases hij : i = j
    · obtain ⟨a, ha, hab⟩ := hb i
      exact ⟨a, ha, hab, fun hne => False.elim (hne hij)⟩
    · obtain ⟨a, ha, hab⟩ := hj i hij
      exact ⟨a, hB.subset ha, hab, fun _ => ha⟩
  choose a ha hab haB using hex
  refine ⟨term.eval tD a, hterm a ha j haB, ?_⟩
  rw [h.map_term]
  exact congrArg (fun args => term.eval tE args) (funext hab)

def powerSubset (B : Set D) (X : Type) : Set (X → D) := {a | ∀ x, a x ∈ B}

theorem IsSubuniverse.power
    {t : (Fin k → D) → D} {B : Set D} (hB : IsSubuniverse t B) (X : Type) :
    IsSubuniverse (powerOperation t) (powerSubset B X) := by
  intro a ha x
  exact hB (fun i => a i x) (fun i => ha i x)

theorem Absorbs.power
    {t : (Fin k → D) → D} {A B : Set D} (hB : Absorbs t A B) (X : Type) :
    Absorbs (powerOperation t) (powerSubset A X) (powerSubset B X) := by
  obtain ⟨n, hn, term, hterm⟩ := hB.witness
  refine ⟨fun a ha x => hB.subset (ha x), hB.ambient_closed.power X,
    hB.closed.power X, n, hn, term, ?_⟩
  intro a ha j hj x
  rw [eval_powerOperation]
  exact hterm (fun i => a i x) (fun i => ha i x) j (fun i hi => hj i hi x)

def coordinateHom (t : (Fin k → D) → D) (x : X) :
    OperationHom (powerOperation (X := X) t) t := ⟨fun a => a x, fun _ => rfl⟩

end ImpDichotomy.Algebra
