import ImpDichotomy.CSP.HeterogeneousGlobalBridges
import ImpDichotomy.CSP.PrimeReplacementAlgebras
import ImpDichotomy.CSP.FiniteSumSolutionHyperplanes

/-!
# Actual prime extensions from a linked connected system

The proved global bridge theorem constructs a full-diagonal self-bridge
at each occurring variable of a linked connected system.  The local prime
extension and the actual one-variable constraint replacement then follow
from the proved bridge theorem.  The final solution-fiber equation is
obtained without a supplied bridge, prime extension, affine equation,
or source-sum idempotence premise.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ} {P : System X A m}

def System.Occurs (P : System X A m) (x : X) : Prop := Nonempty (OccurrenceAt P x)

def System.IsLinked (P : System X A m) : Prop :=
  ∀ x, P.Occurs x → ∀ a b : A x, (a, b) ∈ P.LinkedPairs x x

theorem compatibleRelation_leftProjection_closed {U V : Type} {r : ℕ}
    {tU : (Fin r → U) → U} {tV : (Fin r → V) → V} {R : Set (U × V)}
    (hR : CompatibleRelation tU tV R) : IsSubuniverse tU (Prod.fst '' R) := by
  classical
  intro a ha
  choose b hb using fun j => Relations.mem_leftProjection_iff.mp (ha j)
  exact Relations.mem_leftProjection_iff.mpr ⟨tV b, hR a b hb⟩


variable [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

namespace ForkData

theorem full_self_bridge_of_linked
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected) (hlinked : P.IsLinked)
    (o : Occurrence P) :
    ∃ B : Set ((A o.var × A o.var) × (A o.var × A o.var)),
      Relations.IsBridge (F.congruence o) (F.congruence o) B ∧ Relations.bridgeDiagonal B = Set.univ := by
  obtain ⟨B, hB, hcontains⟩ := F.global_bridge hcycle hconnected o o
  refine ⟨B, hB, Set.eq_univ_of_forall ?_⟩
  rintro ⟨a, b⟩
  exact hcontains (hlinked o.var ⟨⟨o, rfl⟩⟩ a b)

/-- The actual local prime-extension conclusion used in source 9.15.
The full bridge is constructed from actual linked paths and connectedness. -/
theorem exists_prime_constraint_extension_of_linked
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected) (hlinked : P.IsLinked)
    (selected : Fin m) (i : (P.constraint selected).Index)
    (hw : IsSpecialWeakNearUnanimity (w ((P.constraint selected).scope i))) (hk : 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ IsIdempotent (sumOperation (G := ZMod p) (k := k)) ∧
      ∃ ζ : Set ((∀ j, A ((P.constraint selected).scope j)) × ZMod p),
        CompatibleRelation (Relations.productOperation (fun j => w ((P.constraint selected).scope j)))
          (sumOperation (G := ZMod p) (k := k)) ζ ∧
        (P.constraint selected).relation ⊂ Prod.fst '' ζ ∧
        ∀ a, (a, 0) ∈ ζ ↔ a ∈ (P.constraint selected).relation := by
  obtain ⟨B, hB, hfull⟩ := F.full_self_bridge_of_linked hcycle hconnected hlinked ⟨selected, i⟩
  exact (F.critical selected).exists_prime_constraint_extension (F.subdirect selected) i
    (F.rectangular selected i) hw hk hB hfull

/-- One actual selected constraint is replaced and one actual prime
variable is added; the whole extended system retains its operations. -/
theorem exists_prime_replacement_of_linked
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected) (hlinked : P.IsLinked)
    (selected : Fin m) (i : (P.constraint selected).Index)
    (hw : IsSpecialWeakNearUnanimity (w ((P.constraint selected).scope i))) (hk : 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ IsIdempotent (sumOperation (G := ZMod p) (k := k)) ∧
      ∃ ζ : Set ((∀ j, A ((P.constraint selected).scope j)) × ZMod p),
        (P.constraint selected).relation ⊂ Prod.fst '' ζ ∧
        (primeReplacement P selected ζ).PreservedBy
          (extendedOperations w (sumOperation (G := ZMod p) (k := k))) ∧
        ∀ a : ∀ x, A x,
          extendAssignment a (0 : ZMod p) ∈ (primeReplacement P selected ζ).Solutions ↔
            a ∈ P.Solutions := by
  obtain ⟨B, hB, hfull⟩ := F.full_self_bridge_of_linked hcycle hconnected hlinked ⟨selected, i⟩
  have hP : P.PreservedBy w := fun j => (F.critical j).meet_irreducible.closed
  exact exists_primeReplacement P selected w hP (F.critical selected) (F.subdirect selected) i
    (F.rectangular selected i) hw hk hB hfull

/-- The connected critical case of the source 5.7 linear conclusion,
including arbitrary finite source groups and ignored prime factors. -/
theorem exists_prime_equation_of_linked_connected
    {V : Type} [AddCommGroup V] [Finite V] {L : X → Type} [∀ x, AddCommGroup (L x)]
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected) (hlinked : P.IsLinked)
    (selected : Fin m) (i : (P.constraint selected).Index)
    (hw : IsSpecialWeakNearUnanimity (w ((P.constraint selected).scope i))) (hk : 2 ≤ k)
    (q : ∀ x, OperationHom (w x) (sumOperation (G := L x) (k := k)))
    (φ : V →+ ∀ x, L x)
    (hweaker : ∀ S : Set (∀ j, A ((P.constraint selected).scope j)),
      IsSubuniverse (Relations.productOperation (fun j => w ((P.constraint selected).scope j))) S →
      (P.constraint selected).relation ⊂ S →
      parameterSolutions (P.replaceRelation selected S) (fun x => q x) φ = Set.univ) :
    parameterSolutions P (fun x => q x) φ = ∅ ∨
      parameterSolutions P (fun x => q x) φ = Set.univ ∨
      ∃ p : ℕ, p.Prime ∧ ∃ f : V →+ ZMod p, ∃ b : ZMod p,
        f ≠ 0 ∧ Function.Surjective f ∧ f.ker.index = p ∧
        ∀ v, v ∈ parameterSolutions P (fun x => q x) φ ↔ f v = b := by
  obtain ⟨p, hp, _, ζ, hζ, hstrict, hzeroR⟩ :=
    F.exists_prime_constraint_extension_of_linked hcycle hconnected hlinked selected i hw hk
  letI : Fact p.Prime := ⟨hp⟩
  have hP : P.PreservedBy w := fun j => (F.critical j).meet_irreducible.closed
  have hpreserved := primeReplacement_preserved selected hP hζ
  have hzero := primeReplacement_zero_section P selected ζ hzeroR
  rcases parameterSolutions_prime_equation_of_finite_sum P selected ζ hpreserved hzero q φ
      (hweaker _ (compatibleRelation_leftProjection_closed hζ) hstrict) hk with hempty | hfull | heq
  · exact Or.inl hempty
  · exact Or.inr (Or.inl hfull)
  · exact Or.inr (Or.inr ⟨p, hp, heq⟩)

end ForkData
end ImpDichotomy.CSP.Heterogeneous
