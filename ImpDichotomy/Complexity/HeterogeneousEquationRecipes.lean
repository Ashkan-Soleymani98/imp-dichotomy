import ImpDichotomy.Complexity.MachineIndexedPrimeEquations
import ImpDichotomy.CSP.HeterogeneousAffineCatalogue

/-! # Exact natural-coefficient recipes for heterogeneous affine equations -/

namespace ImpDichotomy.Complexity.IndexedPrimeEquationMachine

open Algebra CSP CSP.HeterogeneousAffine CSP.PrimeAffine
open scoped BigOperators

def Equation.Holds (e : Equation) (values : ∀ p : ℕ, ℕ → ZMod p) : Prop :=
  (e.2.2.map (fun t => (t.2 : ZMod e.1) * values e.1 t.1)).sum = (e.2.1 : ZMod e.1)

def falseRecipe : EquationRecipe := (2,(1,[]))

variable {r k : ℕ} {A : Fin r → Type} {w : ∀ i, (Fin k → A i) → A i}
variable (W : ∀ i, LinearWitness (w i))

noncomputable def encodeEquation (e : MixedEquation (prime W)) : EquationRecipe :=
  match e with
  | none => falseRecipe
  | some ⟨i,c,b⟩ => (prime W i,(b.val,
      ((Finset.univ : Finset (Fin (Fintype.card (Coordinate W)))).filter
        (fun j => prime W j = prime W i)).toList.map
          (fun j => ((((coordinateEquiv W).symm j).1.val,((coordinateEquiv W).symm j).2.val),(c j).val))))

noncomputable def encodeCatalogue (R : Set (∀ i, A i)) : List EquationRecipe :=
  (catalogue W R).toList.map (encodeEquation W)

def Agrees (width : ℕ) (scope : Fin r → ℕ) (row : ∀ i, A i)
    (values : ∀ p : ℕ, ℕ → ZMod p) : Prop :=
  ∀ i j, values ((W i).prime j) (scope i * width + j.val) = (W i).equiv (row i) j

private theorem agrees_cast {p q : ℕ} (h : q=p) (values : ∀ p : ℕ, ℕ → ZMod p)
    (x : ℕ) (a : ZMod q) (ha : values q x=a) : values p x=primeCastHom h a := by
  subst p
  exact ha

theorem equation_encodeEquation_holds (width : ℕ) (scope : Fin r → ℕ) (row : ∀ i, A i)
    (values : ∀ p : ℕ, ℕ → ZMod p) (hagree : Agrees W width scope row values)
    (e : MixedEquation (prime W)) :
    (equation width (encodeEquation W e,List.ofFn scope)).Holds values ↔
      e.Holds (prime W) (flatten W row) := by
  classical
  cases e with
  | none =>
    change (([] : List (ZMod 2)).sum=(1 : ZMod 2)) ↔ False
    simp
  | some e =>
    rcases e with ⟨i,c,b⟩
    letI : NeZero (prime W i) := ⟨(prime_isPrime W i).ne_zero⟩
    change (((equation width (encodeEquation W (some ⟨i,c,b⟩),List.ofFn scope)).2.2.map
      (fun t => (t.2 : ZMod (prime W i)) * values (prime W i) t.1)).sum =
      (b.val : ZMod (prime W i))) ↔ mixedPrimeLinearValue (prime W) c (flatten W row)=b
    rw [ZMod.natCast_zmod_val]
    have hsum :
        ((equation width (encodeEquation W (some ⟨i,c,b⟩),List.ofFn scope)).2.2.map
          (fun t => (t.2 : ZMod (prime W i)) * values (prime W i) t.1)).sum =
          mixedPrimeLinearValue (prime W) c (flatten W row) := by
      simp only [equation,encodeEquation,List.map_map,Function.comp_def,term,
        BlockScopeMachine.entry,List.getElem?_ofFn,Fin.is_lt,decide_true,dite_true,
        Option.getD_some,ZMod.natCast_zmod_val,Finset.sum_map_toList]
      unfold mixedPrimeLinearValue
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : prime W j=prime W i
      · rw [dif_pos hj,if_pos hj]
        apply congrArg (fun z => c j*z)
        exact agrees_cast hj values _ _ (hagree ((coordinateEquiv W).symm j).1
          ((coordinateEquiv W).symm j).2)
      · rw [dif_neg hj,if_neg hj]
    exact hsum ▸ Iff.rfl

theorem mem_iff_encoded_catalogue (hk : 2 ≤ k) (hid : ∀ i, IsIdempotent (w i))
    {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (fun (args : Fin k → ∀ i, A i) i => w i (fun q => args q i)) R)
    (width : ℕ) (scope : Fin r → ℕ) (row : ∀ i, A i)
    (values : ∀ p : ℕ, ℕ → ZMod p) (hagree : Agrees W width scope row values) :
    row ∈ R ↔ ∀ e ∈ constraint width (List.ofFn scope,encodeCatalogue W R), e.Holds values := by
  rw [mem_iff_catalogue W hk hid hR row]
  simp only [constraint,encodeCatalogue,List.map_map,Function.comp_def,List.forall_mem_map,
    Finset.mem_toList,equation_encodeEquation_holds W width scope row values hagree]

@[simp]
theorem falseRecipe_holds (width : ℕ) (scope : List ℕ) (values : ∀ p : ℕ, ℕ → ZMod p) :
    ¬ (equation width (falseRecipe,scope)).Holds values := by
  change ¬ (([] : List (ZMod 2)).sum=(1 : ZMod 2))
  simp

end ImpDichotomy.Complexity.IndexedPrimeEquationMachine
