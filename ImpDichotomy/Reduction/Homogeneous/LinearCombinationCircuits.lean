import ImpDichotomy.Reduction.Homogeneous.CircuitPolynomials

/-! # An actual straight-line circuit for an explicit linear combination

Each term adds exactly one scaling gate and one addition gate. The zero
combination has one scaling-by-zero gate and reads the existing scale
input. This includes the zero polynomial and does not require a monomial
table for the constant term.
-/

namespace ImpDichotomy.Reduction.Homogeneous

structure CircuitProgram (I : Type) where
  gateCount : ℕ
  circuit : Circuit I gateCount
  outputRef : I ⊕ Fin gateCount

namespace CircuitProgram

def output {I V : Type} [Add V] [SMul ℚ V] (P : CircuitProgram I) (input : I → V) : V :=
  P.circuit.output P.outputRef input

def zero {I : Type} (scale : I) : CircuitProgram I where
  gateCount := 1
  circuit := .append .empty (.scale 0 (.inl scale))
  outputRef := .inr (Fin.last 0)

def addTerm {I : Type} (P : CircuitProgram I) (c : ℚ) (i : I) : CircuitProgram I where
  gateCount := P.gateCount+2
  circuit := .append (.append P.circuit (.scale c (.inl i)))
    (.add (Sum.map id Fin.castSucc P.outputRef) (.inr (Fin.last P.gateCount)))
  outputRef := .inr (Fin.last (P.gateCount+1))

@[simp] theorem output_zero {I V : Type} [AddCommMonoid V] [Module ℚ V]
    (scale : I) (input : I → V) : (zero scale).output input=0 := by
  simp [output,zero,Circuit.output,Circuit.run,CircuitGate.eval,Fin.snoc]

theorem output_addTerm {I V : Type} [Add V] [SMul ℚ V]
    (P : CircuitProgram I) (c : ℚ) (i : I) (input : I → V) :
    (P.addTerm c i).output input=P.output input+c • input i := by
  rcases P with ⟨n,C,out⟩
  cases out with
  | inl a => simp [output,addTerm,Circuit.output,Circuit.run,CircuitGate.eval]
  | inr a => simp [output,addTerm,Circuit.output,Circuit.run,CircuitGate.eval]

def linearCombination {I : Type} (scale : I) : List (ℚ × I) → CircuitProgram I
  | [] => zero scale
  | (c,i)::terms => (linearCombination scale terms).addTerm c i

theorem linearCombination_gateCount {I : Type} (scale : I) (terms : List (ℚ × I)) :
    (linearCombination scale terms).gateCount=2*terms.length+1 := by
  induction terms with
  | nil => rfl
  | cons t terms ih => simp only [linearCombination,addTerm,ih,List.length_cons]; omega

theorem linearCombination_output {I V : Type} [AddCommMonoid V] [Module ℚ V]
    (scale : I) (terms : List (ℚ × I)) (input : I → V) :
    (linearCombination scale terms).output input=(terms.map (fun t => t.1 • input t.2)).sum := by
  induction terms with
  | nil => exact output_zero scale input
  | cons t terms ih =>
    rw [linearCombination,output_addTerm,ih,List.map_cons,List.sum_cons,add_comm]

end CircuitProgram

end ImpDichotomy.Reduction.Homogeneous
