import ImpDichotomy.CSP.PrimeReplacementAlgebras
import ImpDichotomy.CSP.PrimeHyperplanes

/-!
# Actual solution fibers of a prime constraint replacement

The lifted relation is defined by solutions of the concrete extended
system and their images under actual coordinate homomorphisms.  We prove
its compatibility, its exact zero section, and its first projection from
the semantics of replacing one constraint.  Thus the final prime-index
linear theorem applies to genuine solution fibers, not to a supplied
abstract relation or a supplied affine equation.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra
open scoped BigOperators

variable {X V K : Type} {A L : X → Type} {m k : ℕ}
    [AddCommGroup V] [AddCommGroup K] [∀ x, AddCommGroup (L x)]

def Realizes (q : ∀ x, A x → L x) (φ : V →+ ∀ x, L x)
    (v : V) (a : ∀ x, A x) : Prop := ∀ x, q x (a x) = φ v x

def parameterSolutions (P : System X A m) (q : ∀ x, A x → L x) (φ : V →+ ∀ x, L x) : Set V :=
  {v | ∃ a ∈ P.Solutions, Realizes q φ v a}

def primeSolutionRelation (P : System X A m) (selected : Fin m)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K))
    (q : ∀ x, A x → L x) (φ : V →+ ∀ x, L x) : Set (V × K) :=
  {r | ∃ a : ∀ x, A x,
    extendAssignment a r.2 ∈ (primeReplacement P selected ζ).Solutions ∧ Realizes q φ r.1 a}

theorem primeSolutionRelation_zero_section (P : System X A m) (selected : Fin m)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K))
    (hzero : ∀ t, (t, 0) ∈ ζ ↔ t ∈ (P.constraint selected).relation)
    (q : ∀ x, A x → L x) (φ : V →+ ∀ x, L x) (v : V) :
    (v, 0) ∈ primeSolutionRelation P selected ζ q φ ↔ v ∈ parameterSolutions P q φ := by
  constructor
  · rintro ⟨a, ha, hreal⟩
    exact ⟨a, (primeReplacement_zero_section P selected ζ hzero a).mp ha, hreal⟩
  · rintro ⟨a, ha, hreal⟩
    exact ⟨a, (primeReplacement_zero_section P selected ζ hzero a).mpr ha, hreal⟩

omit [AddCommGroup K] in
theorem primeSolutionRelation_projection (P : System X A m) (selected : Fin m)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K))
    (q : ∀ x, A x → L x) (φ : V →+ ∀ x, L x) :
    Prod.fst '' primeSolutionRelation P selected ζ q φ =
      parameterSolutions (P.replaceRelation selected (Prod.fst '' ζ)) q φ := by
  ext v
  rw [Relations.mem_leftProjection_iff]
  constructor
  · rintro ⟨z, a, ha, hreal⟩
    exact ⟨a, (primeReplacement_projection P selected ζ a).mp ⟨z, ha⟩, hreal⟩
  · rintro ⟨a, ha, hreal⟩
    obtain ⟨z, hz⟩ := (primeReplacement_projection P selected ζ a).mpr ha
    exact ⟨z, a, hz, hreal⟩

theorem primeSolutionRelation_compatible (P : System X A m) (selected : Fin m)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K))
    {w : ∀ x, (Fin k → A x) → A x}
    (hP : (primeReplacement P selected ζ).PreservedBy
      (extendedOperations w (sumOperation (G := K) (k := k))))
    (q : ∀ x, OperationHom (w x) (sumOperation (G := L x) (k := k)))
    (φ : V →+ ∀ x, L x) :
    CompatibleRelation (sumOperation (G := V) (k := k))
      (sumOperation (G := K) (k := k))
      (primeSolutionRelation P selected ζ (fun x => q x) φ) := by
  classical
  intro v z hvz
  choose a ha hreal using hvz
  let b : ∀ x, A x := Relations.productOperation w a
  have hclosed := System.solutions_closed hP (fun j => extendAssignment (a j) (z j)) ha
  have hcombine : Relations.productOperation (extendedOperations w (sumOperation (G := K)))
      (fun j => extendAssignment (a j) (z j)) = extendAssignment b (sumOperation z) := by
    funext x
    cases x with
    | inl x => rfl
    | inr x => cases x; rfl
  refine ⟨b, hcombine ▸ hclosed, ?_⟩
  intro x
  change q x (w x (fun j => a j x)) = φ (∑ j, v j) x
  rw [(q x).map_operation]
  change (∑ j, q x (a j x)) = φ (∑ j, v j) x
  calc
    _ = ∑ j, φ (v j) x := Finset.sum_congr rfl (fun j _ => hreal j x)
    _ = _ := by
      simpa only [Finset.sum_apply] using
        (congrArg (fun f => f x) (map_sum φ v Finset.univ)).symm

/-- Product sums agree with the two separate sums, without a carrier equivalence. -/
theorem sumOperation_prod (a : Fin k → V × K) :
    sumOperation a = (sumOperation (fun j => (a j).1), sumOperation (fun j => (a j).2)) := by
  apply Prod.ext
  · exact map_sum (AddMonoidHom.fst V K) a Finset.univ
  · exact map_sum (AddMonoidHom.snd V K) a Finset.univ

theorem primeSolutionRelation_closed (P : System X A m) (selected : Fin m)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K))
    {w : ∀ x, (Fin k → A x) → A x}
    (hP : (primeReplacement P selected ζ).PreservedBy
      (extendedOperations w (sumOperation (G := K) (k := k))))
    (q : ∀ x, OperationHom (w x) (sumOperation (G := L x) (k := k)))
    (φ : V →+ ∀ x, L x) :
    IsSubuniverse (sumOperation (G := V × K) (k := k))
      (primeSolutionRelation P selected ζ (fun x => q x) φ) := by
  intro a ha
  rw [sumOperation_prod]
  exact primeSolutionRelation_compatible P selected ζ hP q φ
    (fun j => (a j).1) (fun j => (a j).2) ha

theorem sumOperation_prod_idempotent
    (hV : IsIdempotent (sumOperation (G := V) (k := k)))
    (hK : IsIdempotent (sumOperation (G := K) (k := k))) :
    IsIdempotent (sumOperation (G := V × K) (k := k)) := by
  intro a
  rw [sumOperation_prod, hV a.1, hK a.2]

end ImpDichotomy.CSP.Heterogeneous
