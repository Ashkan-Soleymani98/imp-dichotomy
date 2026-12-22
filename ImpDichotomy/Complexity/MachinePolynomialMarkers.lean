import ImpDichotomy.Complexity.MachineFixedTuples
import ImpDichotomy.Complexity.MachineListMapIndexedContext
import ImpDichotomy.Complexity.MachinePrefixUnit
import ImpDichotomy.Complexity.MachineFiniteData

/-!
# Genuine machines for polynomially many loop markers

The polynomial is fixed program data. Every input-dependent traversal is
over an actual list or a fixed-degree tuple list. In particular this does
not implement a value-sized loop from an arbitrary binary natural input.
-/

namespace ImpDichotomy.Complexity.PolynomialMarkerMachine

open Turing Computability MachineComposition

abbrev encoding : FinEncoding (List Unit) := FoldMachine.listEncoding PrefixParserMachine.unitEncoding

def monomial (degree coefficient : ℕ) (xs : List Unit) : List Unit :=
  (FixedTupleMachine.tuples xs degree).flatMap (fun _ => List.replicate coefficient ())

def sumTerms : List (ℕ × ℕ) → List Unit → List Unit
  | [], _ => []
  | (degree,coefficient)::terms, xs => monomial degree coefficient xs ++ sumTerms terms xs

noncomputable def markers (p : Polynomial ℕ) (xs : List Unit) : List Unit :=
  sumTerms (p.support.toList.map (fun j => (j,p.coeff j))) xs

theorem monomial_length (degree coefficient : ℕ) (xs : List Unit) :
    (monomial degree coefficient xs).length = coefficient * xs.length^degree := by
  simp [monomial,List.length_flatMap,FixedTupleMachine.tuples_length,Nat.mul_comm]

theorem sumTerms_length (terms : List (ℕ × ℕ)) (xs : List Unit) :
    (sumTerms terms xs).length = (terms.map (fun t => t.2*xs.length^t.1)).sum := by
  induction terms with
  | nil => rfl
  | cons t terms ih => cases t; simp [sumTerms,monomial_length,ih]

theorem markers_length (p : Polynomial ℕ) (xs : List Unit) :
    (markers p xs).length = p.eval xs.length := by
  rw [markers,sumTerms_length,Polynomial.eval_eq_sum]
  simp only [List.map_map,Function.comp_def,Polynomial.sum]
  exact Finset.sum_map_toList _ _

noncomputable def monomialComputableInPolyTime (degree coefficient : ℕ) :
    TM2ComputableInPolyTime encoding encoding (monomial degree coefficient) := by
  have hconst := constantEncodedComputableInPolyTime
    (FoldMachine.listEncoding PrefixParserMachine.unitEncoding) encoding (List.replicate coefficient ())
  have hflat := ListFlattenMachine.flatMapComputableInPolyTime
    (FoldMachine.listEncoding PrefixParserMachine.unitEncoding) PrefixParserMachine.unitEncoding
    (fun _ : List Unit => List.replicate coefficient ()) hconst
  simpa only [Function.comp_def,monomial,encoding] using MachineComposition.comp
    (FixedTupleMachine.computableInPolyTime PrefixParserMachine.unitEncoding degree) hflat

noncomputable def sumTermsComputableInPolyTime : (terms : List (ℕ × ℕ)) →
    TM2ComputableInPolyTime encoding encoding (sumTerms terms)
  | [] => constantEncodedComputableInPolyTime encoding encoding []
  | (degree,coefficient)::terms => by
    have h := MachineComposition.comp
      (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
        (monomialComputableInPolyTime degree coefficient) (sumTermsComputableInPolyTime terms))
      (FoldMachine.appendComputableInPolyTime PrefixParserMachine.unitEncoding)
    simpa only [Function.comp_def,sumTerms,encoding] using h

noncomputable def computableInPolyTime (p : Polynomial ℕ) :
    TM2ComputableInPolyTime encoding encoding (markers p) :=
  sumTermsComputableInPolyTime _

/-- Turn an actual input word into its explicit unary size. -/
noncomputable def wordMarkersComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding encoding (fun xs : Bits => xs.map (fun _ => ())) := by
  refine encodedMapComputableInPolyTime bitsEncoding encoding (fun xs : Bits => xs.map (fun _ => ()))
    (fun _ => FoldMachine.ListSymbol.separator) FoldMachine.ListSymbol.separator ?_
  intro xs
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simpa only [bitsEncoding,List.map_cons,encoding,FoldMachine.listEncoding,
      FoldMachine.encodeList_cons,PrefixParserMachine.unitEncoding,List.map_nil,
      List.nil_append,List.singleton_append] using congrArg (List.cons .separator) ih

noncomputable def onWordComputableInPolyTime (p : Polynomial ℕ) :
    TM2ComputableInPolyTime bitsEncoding encoding (fun xs : Bits => markers p (xs.map (fun _ => ()))) :=
  MachineComposition.comp wordMarkersComputableInPolyTime (computableInPolyTime p)

@[simp] theorem markers_on_word_length (p : Polynomial ℕ) (xs : Bits) :
    (markers p (xs.map (fun _ => ()))).length = p.eval xs.length := by
  rw [markers_length,List.length_map]

end ImpDichotomy.Complexity.PolynomialMarkerMachine
