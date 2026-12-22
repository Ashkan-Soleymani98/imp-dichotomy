import ImpDichotomy.Complexity.MachineBooleanWord
import ImpDichotomy.Complexity.MachineFiniteWordDecode
import ImpDichotomy.Complexity.MachineRationalRows
import ImpDichotomy.Algorithm.ExecutablePairEquations

/-! # Actual finite local component-equation recipes

For fixed left and right assignment counts, the Boolean edge table is a
finite carrier. The checked dictionary scanner recognizes its exact binary
word and the checked finite-word emitter writes every signed component row,
in the existing least-representative order. Isolated vertices are included.
Malformed words select the empty-edge graph, giving a total binary program.
The input contains the varying edge table, not a graph-specific oracle.
-/

namespace ImpDichotomy.Complexity.ComponentRecipeMachine

open Turing Computability MachineComposition Algorithm

abbrev Edges (l r : ℕ) := Fin l → Fin r → Bool
abbrev Recipe := List RationalCoefficient × List RationalCoefficient

def recipeEncoding : FinEncoding Recipe := ProductMachine.encoding RationalRowMachine.encoding RationalRowMachine.encoding

def outputEncoding : FinEncoding (List Recipe) := FoldMachine.listEncoding recipeEncoding

def word {l r : ℕ} (edge : Edges l r) : Bits :=
  List.ofFn (fun i : Fin (l*r) => edge (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

theorem word_injective (l r : ℕ) : Function.Injective (word (l := l) (r := r)) := by
  intro E F h
  have hfun := List.ofFn_injective h
  funext a b
  have hv := congrFun hfun (finProdFinEquiv (a,b))
  simpa only [Equiv.symm_apply_apply] using hv

def graph {l r : ℕ} (edge : Edges l r) : FiniteBoolGraph (l+r) :=
  numberedBipartiteGraph (Equiv.refl (Fin l)) (Equiv.refl (Fin r)) edge

def recipe {l r : ℕ} (edge : Edges l r) (root : Fin (l+r)) : Recipe :=
  (List.ofFn (fun a : Fin l => RationalCoefficient.ofRat
      (executableComponentCoefficient (Equiv.refl (Fin l)) (Equiv.refl (Fin r)) edge root
        (finSumFinEquiv (.inl a)))),
    List.ofFn (fun b : Fin r => RationalCoefficient.ofRat
      (executableComponentCoefficient (Equiv.refl (Fin l)) (Equiv.refl (Fin r)) edge root
        (finSumFinEquiv (.inr b)))))

def recipes {l r : ℕ} (edge : Edges l r) : List Recipe :=
  (graph edge).representativeList.map (recipe edge)

noncomputable def decode (l r : ℕ) (bits : Bits) : Edges l r :=
  FiniteWordDecodeMachine.decode word (fun _ _ => false) bits

noncomputable def fromBits (l r : ℕ) (bits : Bits) : List Recipe := recipes (decode l r bits)

noncomputable def computableInPolyTime (l r : ℕ) :
    TM2ComputableInPolyTime bitsEncoding outputEncoding (fromBits l r) := by
  have hd := FiniteWordDecodeMachine.computableInPolyTime (word (l := l) (r := r)) (fun _ _ => false)
  have hr := finiteInputFunctionComputableInPolyTime outputEncoding .separator (recipes (l := l) (r := r))
  simpa only [Function.comp_def,fromBits,decode] using MachineComposition.comp hd hr

noncomputable def fromListComputableInPolyTime (l r : ℕ) :
    TM2ComputableInPolyTime (FoldMachine.listEncoding finEncodingBoolBool) outputEncoding (fromBits l r) := by
  simpa only [Function.comp_def,id_eq] using MachineComposition.comp BooleanWordMachine.computableInPolyTime
    (computableInPolyTime l r)

theorem fromBits_word {l r : ℕ} (edge : Edges l r) : fromBits l r (word edge)=recipes edge := by
  rw [fromBits,decode,FiniteWordDecodeMachine.decode_word word (word_injective l r)]

@[simp] theorem recipe_left_length {l r : ℕ} (edge : Edges l r) (root : Fin (l+r)) :
    (recipe edge root).1.length=l := by simp [recipe]

@[simp] theorem recipe_right_length {l r : ℕ} (edge : Edges l r) (root : Fin (l+r)) :
    (recipe edge root).2.length=r := by simp [recipe]

@[simp] theorem recipes_length {l r : ℕ} (edge : Edges l r) :
    (recipes edge).length=executablePairRowCount (Equiv.refl (Fin l)) (Equiv.refl (Fin r)) edge := by
  simp only [recipes,List.length_map,executablePairRowCount,graph]

theorem recipes_length_le {l r : ℕ} (edge : Edges l r) : (recipes edge).length≤l+r :=
  by
    simpa only [recipes,List.length_map] using (graph edge).representativeList_length_le

theorem recipe_left_get {l r : ℕ} (edge : Edges l r) (root : Fin (l+r)) (a : Fin l) :
    ((recipe edge root).1.get ⟨a.val,by simp⟩).value =
      executableComponentCoefficient (Equiv.refl (Fin l)) (Equiv.refl (Fin r)) edge root
        (finSumFinEquiv (.inl a)) := by
  simp [recipe]

theorem recipe_right_get {l r : ℕ} (edge : Edges l r) (root : Fin (l+r)) (b : Fin r) :
    ((recipe edge root).2.get ⟨b.val,by simp⟩).value =
      executableComponentCoefficient (Equiv.refl (Fin l)) (Equiv.refl (Fin r)) edge root
        (finSumFinEquiv (.inr b)) := by
  simp [recipe]

end ImpDichotomy.Complexity.ComponentRecipeMachine
