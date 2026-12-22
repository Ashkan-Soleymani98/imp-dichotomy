import ImpDichotomy.Complexity.InputCodec
import ImpDichotomy.Complexity.CodecValidation

/-!
# The same binary syntax before dependent bound validation

Relation names and variable positions are natural numbers. Scopes and factor
lists retain their existing list framing. Names, arities, variable bounds and
degree bounds are validated afterward. The canonical words of every original
input are proved identical, so this does not introduce a replacement format.
-/

namespace ImpDichotomy.Complexity.BinaryInput.Unbounded

abbrev ConstraintData := ℕ × List ℕ
abbrev TermData := RationalCoefficient × List ℕ
abbrev InputData := List Unit × (List ConstraintData × List TermData)

def constraintCodec : PrefixCodec ConstraintData := PrefixCodec.nat.prod (PrefixCodec.list PrefixCodec.nat)
def termCodec : PrefixCodec TermData := rationalCodec.prod (PrefixCodec.list PrefixCodec.nat)
def inputCodec : PrefixCodec InputData :=
  (PrefixCodec.list PrefixCodec.unit).prod
    ((PrefixCodec.list constraintCodec).prod (PrefixCodec.list termCodec))

theorem constraintCodec_exact : constraintCodec.Exact := PrefixCodec.nat_exact.prod PrefixCodec.nat_exact.list
theorem termCodec_exact : termCodec.Exact := rationalCodec_exact.prod PrefixCodec.nat_exact.list
theorem inputCodec_exact : inputCodec.Exact :=
  PrefixCodec.unit_exact.list.prod (constraintCodec_exact.list.prod termCodec_exact.list)

def eraseConstraint {D : Type} {Γ : Language D} {n : ℕ} (c : Constraint Γ (Fin n)) : ConstraintData :=
  (c.symbol.val, List.ofFn (fun i => (c.scope i).val))

def eraseTerm {n d : ℕ} (t : Term (Fin n) d) : TermData := (t.coefficient, t.factors.map Fin.val)

def eraseInput {D : Type} {Γ : Language D} {d : ℕ} (q : Input Γ d) : InputData :=
  (q.declarations, (q.constraints.map eraseConstraint, q.polynomial.terms.map eraseTerm))

theorem constraint_encode_erase {D : Type} (Γ : Language D) (n : ℕ) (c : Constraint Γ (Fin n)) :
    (BinaryInput.constraintCodec Γ n).encode c = constraintCodec.encode (eraseConstraint c) := by
  change PrefixCodec.nat.encode c.symbol.val ++
      PrefixCodec.encodeList (PrefixCodec.fin n) (List.ofFn c.scope) =
    PrefixCodec.nat.encode c.symbol.val ++
      PrefixCodec.encodeList PrefixCodec.nat (List.ofFn (fun i => (c.scope i).val))
  rw [PrefixCodec.encodeList_map (PrefixCodec.fin n) PrefixCodec.nat Fin.val (fun _ => rfl)]
  simp only [List.map_ofFn, Function.comp_def]

theorem term_encode_erase (n d : ℕ) (t : Term (Fin n) d) :
    (BinaryInput.termCodec (PrefixCodec.fin n) d).encode t = termCodec.encode (eraseTerm t) := by
  change rationalCodec.encode t.coefficient ++ PrefixCodec.encodeList (PrefixCodec.fin n) t.factors =
    rationalCodec.encode t.coefficient ++ PrefixCodec.encodeList PrefixCodec.nat (t.factors.map Fin.val)
  rw [PrefixCodec.encodeList_map (PrefixCodec.fin n) PrefixCodec.nat Fin.val (fun _ => rfl)]

theorem input_encode_erase {D : Type} (Γ : Language D) (d : ℕ) (q : Input Γ d) :
    (BinaryInput.inputCodec Γ d).encode q = inputCodec.encode (eraseInput q) := by
  change (PrefixCodec.list PrefixCodec.unit).encode q.declarations ++
      (PrefixCodec.encodeList (BinaryInput.constraintCodec Γ q.declarations.length) q.constraints ++
        PrefixCodec.encodeList (BinaryInput.termCodec (PrefixCodec.fin q.declarations.length) d) q.polynomial.terms) =
    (PrefixCodec.list PrefixCodec.unit).encode q.declarations ++
      (PrefixCodec.encodeList constraintCodec (q.constraints.map eraseConstraint) ++
        PrefixCodec.encodeList termCodec (q.polynomial.terms.map eraseTerm))
  rw [PrefixCodec.encodeList_map _ constraintCodec eraseConstraint (constraint_encode_erase Γ _),
    PrefixCodec.encodeList_map _ termCodec eraseTerm (term_encode_erase _ d)]

theorem eraseInput_injective {D : Type} (Γ : Language D) (d : ℕ) :
    Function.Injective (eraseInput (Γ := Γ) (d := d)) := by
  intro a b hab
  apply BinaryInput.input_encode_injective Γ d
  rw [input_encode_erase, input_encode_erase, hab]

end ImpDichotomy.Complexity.BinaryInput.Unbounded
