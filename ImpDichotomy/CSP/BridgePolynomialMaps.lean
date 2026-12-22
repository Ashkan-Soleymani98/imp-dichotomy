import ImpDichotomy.CSP.BridgeCoverRestrictions
import ImpDichotomy.Algebra.PolynomialCompleteness
import ImpDichotomy.Algebra.WeakNearUnanimity

/-!
# Unary polynomials preserve actual reflexive bridges

The constant tuples needed for polynomials are supplied by reflexivity.
An induction on the actual syntactic polynomial proves preservation of
all four bridge coordinates.  The unary polynomial maps are also closed
under composition and contain every pointed basic-operation map.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D Y : Type} {k : ℕ} {w : (Fin k → D) → D}

def IsUnaryPolynomial (w : (Fin k → D) → D) (f : D → D) : Prop :=
  ∃ term : PolynomialTerm k D (Fin 1), ∀ a : D, term.eval w (fun _ => a) = f a

theorem isUnaryPolynomial_id (w : (Fin k → D) → D) : IsUnaryPolynomial w id :=
  ⟨.var 0, fun _ => rfl⟩

theorem isUnaryPolynomial_constant (w : (Fin k → D) → D) (a : D) :
    IsUnaryPolynomial w (fun _ => a) := ⟨.constant a, fun _ => rfl⟩

theorem IsUnaryPolynomial.comp {f g : D → D}
    (hf : IsUnaryPolynomial w f) (hg : IsUnaryPolynomial w g) :
    IsUnaryPolynomial w (f ∘ g) := by
  obtain ⟨outer, houter⟩ := hf
  obtain ⟨inner, hinner⟩ := hg
  refine ⟨outer.substitute (fun _ => inner), ?_⟩
  intro a
  rw [PolynomialTerm.eval_substitute]
  simp only [hinner, houter, Function.comp_apply]

theorem isUnaryPolynomial_pointed (w : (Fin k → D) → D) (i : Fin k) (base : D) :
    IsUnaryPolynomial w (pointed w i base) := by
  refine ⟨.node (fun j => if j = i then .var 0 else .constant base), ?_⟩
  intro a
  change w (fun j => (if j = i then PolynomialTerm.var 0 else .constant base).eval
    w (fun _ : Fin 1 => a)) = w (oneException base a i)
  congr 1
  funext j
  by_cases hj : j = i
  · simp only [hj, if_true, PolynomialTerm.eval, oneException]
  · simp only [if_neg hj, PolynomialTerm.eval, oneException]

theorem IsBridge.polynomialTerm_mem {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) (href : BridgeReflexive B)
    (term : PolynomialTerm k D Y) (a₁ a₂ b₁ b₂ : Y → D)
    (hinput : ∀ y, ((a₁ y, a₂ y), (b₁ y, b₂ y)) ∈ B) :
    ((term.eval w a₁, term.eval w a₂), (term.eval w b₁, term.eval w b₂)) ∈ B := by
  induction term with
  | var y => exact hinput y
  | constant a => exact href a
  | node children ih =>
    exact hB.compatible
      (fun j => ((children j).eval w a₁, (children j).eval w a₂))
      (fun j => ((children j).eval w b₁, (children j).eval w b₂)) ih

theorem IsUnaryPolynomial.bridge_mem {f : D → D} (hf : IsUnaryPolynomial w f)
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    {a₁ a₂ b₁ b₂ : D} (hab : ((a₁, a₂), (b₁, b₂)) ∈ B) :
    ((f a₁, f a₂), (f b₁, f b₂)) ∈ B := by
  obtain ⟨term, heval⟩ := hf
  have h := hB.polynomialTerm_mem href term (fun _ => a₁) (fun _ => a₂)
    (fun _ => b₁) (fun _ => b₂) (fun _ => hab)
  simpa only [heval] using h

theorem IsUnaryPolynomial.congruence {f : D → D} (hf : IsUnaryPolynomial w f)
    (c : OperationCongruence w) {a b : D} (hab : c.setoid.r a b) : c.setoid.r (f a) (f b) := by
  obtain ⟨term, heval⟩ := hf
  have h := c.polynomialTerm_compatible term (fun _ => a) (fun _ => b) (fun _ => hab)
  simpa only [heval] using h

end ImpDichotomy.CSP.Relations
