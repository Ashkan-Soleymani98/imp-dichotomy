import ImpDichotomy.Complexity.MachineAffineLearning
import ImpDichotomy.Complexity.LinearParameterFibreCorrectness

/-! # Actual full prime-parameter learning through strictly smaller CSP fibres

The number of parameters is the length of the actual Gaussian direction
list. The zero/unit anchor scan and every coordinate correction are executed
by the actual fibre-query program. The only execution input is a genuine
total polynomial-time smaller-instance TM2 certificate. Correctness of a
single learned equation additionally records the prime-extension bridge,
which must come from the real selected crucial constraint; it is not assumed
for arbitrary CSP solution images.
-/

namespace ImpDichotomy.Complexity.LinearParameterFibreMachine

open Turing Computability MachineComposition Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}
variable (p : ℕ) [Fact p.Prime]

noncomputable def declarations (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : List Unit := (directions p w hm R raw).map (fun _ => ())

noncomputable def declarationsComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) UnitVectorMachine.columnsEncoding (declarations p w hm R) := by
  exact MachineComposition.comp (directionsComputableInPolyTime p w hm R)
    (encodedListMapComputableInPolyTime rowEncoding (singletonEncoding Unit) (fun _ : Row => ())
      (constantEncodedComputableInPolyTime rowEncoding (singletonEncoding Unit) ()))

@[simp] theorem declarations_eq_replicate (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    declarations p w hm R raw=List.replicate (directions p w hm R raw).length () := by
  simp only [declarations,List.map_const']

theorem parameter_count_le (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (hp : p∈primePalette w hm) (raw : ScopedInstanceMachine.Data (D := D)) :
    (declarations p w hm R raw).length≤raw.1.length*blockWidth w hm := by
  rw [declarations_eq_replicate,List.length_replicate]
  exact (ActiveMixedLinearOutputMachine.block_direction_count w hm R raw ⟨p,hp⟩).trans
    (ActiveLinearCoordinateMachine.columns_length_le w hm p raw)

noncomputable def fullLearn (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (alphabet : List (Scalar p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    List (Scalar p) × (List (Scalar p) × Scalar p) :=
  AffineLearningMachine.fullEquation alphabet (test p w hm R solve) (declarations p w hm R raw,raw)

noncomputable def fullLearnComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (alphabet : List (Scalar p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (AnchoredAffineLearningMachine.equationEncoding (F := Scalar p))
      (fullLearn p w hm R alphabet solve) := by
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator (declarationsComputableInPolyTime p w hm R)
    (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))))
    (AffineLearningMachine.computableInPolyTime (ScopedInstanceMachine.encoding (D := D)) alphabet _
      (testComputableInPolyTime p w hm R solve hsolve))

abbrev Parameters (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) := Fin (directions p w hm R raw).length → Scalar p

noncomputable def RealizableParameters (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (R : ℕ) (raw : ScopedInstanceMachine.Data (D := D)) :
    Set (Parameters p w hm R raw) := {parameters | ∃ ψ∈P.Solutions,∀ x,
      LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=assignmentFromValues w hm P hclosed hne
        (LinearProbeAssignmentMachine.values w hm R (probe p w hm R (List.ofFn parameters,raw),raw)) x}

theorem oracle_parameters_correct (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (parameters : Parameters p w hm R raw) :
    test p w hm R solve (List.ofFn parameters,raw)=true ↔
      parameters∈RealizableParameters p w hm P hclosed hne R raw :=
  test_correct_of_smaller p w hm hw P hclosed hne hbound htables hmax hproper raw hraw _ solve hIH

theorem fullLearn_correct_of_affine_parameters (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (alphabet : List (Scalar p)) (complete : ∀ a,a∈alphabet)
    (c : Parameters p w hm R raw) (b : Scalar p)
    (hsection : ∀ v,v∈RealizableParameters p w hm P hclosed hne R raw ↔ AffineLearning.linearValue c v=b)
    (v : Parameters p w hm R raw) :
    (AnchoredAffineLearningMachine.decodeEquation (directions p w hm R raw).length
      (fullLearn p w hm R alphabet solve raw)).Holds v ↔
      v∈RealizableParameters p w hm P hclosed hne R raw := by
  rw [fullLearn,declarations_eq_replicate]
  let o : Parameters p w hm R raw → Bool:=fun v => test p w hm R solve (List.ofFn v,raw)
  have horacle : ∀ v,o v=true ↔ AffineLearning.linearValue c v=b:=fun v =>
    (oracle_parameters_correct p w hm hw P hclosed hne hbound htables hmax hproper raw hraw solve hIH v).trans (hsection v)
  exact (AffineLearningMachine.fullEquation_correct alphabet complete _ raw o (fun _ => rfl) c b horacle v).trans (hsection v).symm

/-- The additional bridge is explicitly semantic: it must identify the zero
section of the actual selected prime extension with realizable parameters.
No runtime or arbitrary affine-image premise is hidden in that bridge. -/
theorem fullLearn_correct_of_prime_extension (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hmax : 1< P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1<(P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (alphabet : List (Scalar p)) (complete : ∀ a,a∈alphabet)
    (extension : Set (Parameters p w hm R raw × Scalar p))
    (hid : IsIdempotent (sumOperation (G := Parameters p w hm R raw × Scalar p) (k := m)))
    (hclosedExtension : IsSubuniverse (sumOperation (G := Parameters p w hm R raw × Scalar p) (k := m)) extension)
    (hprojection : PrimeAffine.FullFirstProjection extension)
    (hbridge : ∀ v,v∈PrimeAffine.zeroSection extension ↔ v∈RealizableParameters p w hm P hclosed hne R raw)
    (v : Parameters p w hm R raw) :
    (AnchoredAffineLearningMachine.decodeEquation (directions p w hm R raw).length
      (fullLearn p w hm R alphabet solve raw)).Holds v ↔
      v∈RealizableParameters p w hm P hclosed hne R raw := by
  obtain ⟨c,b,heq⟩:=PrimeAffine.exists_coefficients_of_prime_extension hm hid hclosedExtension hprojection
  exact fullLearn_correct_of_affine_parameters p w hm hw P hclosed hne hbound htables hmax hproper raw hraw
    solve hIH alphabet complete c b (fun v => (hbridge v).symm.trans (heq v)) v

end ImpDichotomy.Complexity.LinearParameterFibreMachine
