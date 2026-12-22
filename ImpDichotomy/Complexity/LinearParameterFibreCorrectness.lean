import ImpDichotomy.Complexity.MachineLinearParameterFibres

/-! # Exact field combinations and quotient validity of parameter-fibre queries

Every actual parameter word forms a linear combination of the returned
homogeneous directions. Its probe therefore satisfies the quotient equations
whenever the actual Gaussian flag succeeds. Realizability in the original
CSP remains exactly the smaller fibre solver's question.
-/

namespace ImpDichotomy.Complexity.LinearSolutionImage

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

variable (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)

local instance parameterRowPrimeFact (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

theorem fromValues_solution_of_rows (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (values : ∀ p : ℕ,ℕ → ZMod p)
    (hrows : ∀ q : primePalette w hm,coordinates w hm P hclosed hne raw hraw
      (fromValues w hm P hclosed hne values) q∈FiniteFieldPinMachine.solutionSet
        ((PrimeSparseMatrixMachine.equations q.val (ActiveLinearAffineOutputMachine.data w hm R q.val raw)).map
          (PrimeSparseMatrixMachine.vectorEquation q.val (columns w hm q.val raw)))) :
    assignmentFromValues w hm P hclosed hne values∈(LinearQuotientMachine.quotientInstance w P).Solutions := by
  apply (all_equations_iff w hm P hclosed hne hbound htables raw hraw _
    (assignmentFromValues_mem w hm P hclosed hne _) _ (assignmentFromValues_agrees w hm P hclosed hne _)).mpr
  intro e he
  have hp:=program_primes w hm raw e he
  letI : Fact e.1.Prime:=⟨primePalette_primes w hm hp⟩
  have hem : e∈PrimeSparseMatrixMachine.equations e.1 (ActiveLinearAffineOutputMachine.data w hm R e.1 raw):=
    List.mem_filter.mpr ⟨he,by simp [PrimeSparseMatrixMachine.hasPrime]⟩
  have hrow:=hrows ⟨e.1,hp⟩ _ (List.mem_map.mpr ⟨e,hem,rfl⟩)
  have hfun : (fun i => values e.1 ((columns w hm e.1 raw).get i))=
      coordinates w hm P hclosed hne raw hraw (fromValues w hm P hclosed hne values) ⟨e.1,hp⟩ :=
    funext (fun i => (coordinates_fromValues w hm P hclosed hne raw hraw values ⟨e.1,hp⟩ i).symm)
  rw [←hfun] at hrow
  exact (PrimeSparseMatrixMachine.vectorEquation_holds_iff e.1 _
    (columns_nodup_represents w hm e.1 P raw hraw) e
    (ActiveLinearAffineOutputMachine.own_prime_terms w hm e.1 P hclosed hne hbound raw hraw e hem) _).mp hrow

end ImpDichotomy.Complexity.LinearSolutionImage

namespace ImpDichotomy.Complexity.LinearParameterFibreMachine

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine LinearSolutionImage
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}
variable (p : ℕ) [Fact p.Prime]

theorem combination_eq_sum (rows : List Row) (index : ℕ) (parameters : List (Scalar p)) :
    combination p (rows,(index,parameters))=
      ∑ i : Fin rows.length,parameters[i.val]?.getD 0*((rows.get i).2[index]?.getD 0 : ℕ) := by
  have h:=RationalRowMachine.mapFrom_ofFn (contribution p) (index,parameters) 0 rows.length rows.get
  rw [List.ofFn_get] at h
  rw [combination,h,List.sum_ofFn]
  simp only [contribution,Nat.zero_add]

theorem word_eq_ofFn (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : List (Scalar p) × ScopedInstanceMachine.Data (D := D)) :
    word p w hm R input=List.ofFn (fun i : Fin (columns w hm p input.2).length =>
      (combination p (directions p w hm R input.2,(i.val,input.1))).val) := by
  have h:=RationalRowMachine.mapFrom_ofFn (wordEntry p) (directions p w hm R input.2,input.1) 0
    (columns w hm p input.2).length (columns w hm p input.2).get
  rw [List.ofFn_get] at h
  simpa only [wordEntry,Nat.zero_add,word] using h

theorem word_length (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : List (Scalar p) × ScopedInstanceMachine.Data (D := D)) :
    (word p w hm R input).length=(columns w hm p input.2).length := by
  rw [word_eq_ofFn,List.length_ofFn]

theorem wordVector_eq_sum (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : List (Scalar p) × ScopedInstanceMachine.Data (D := D)) :
    wordVector p (columns w hm p input.2).length (word p w hm R input)=
      ∑ i : Fin (directions p w hm R input.2).length,input.1[i.val]?.getD 0 •
        wordVector p (columns w hm p input.2).length ((directions p w hm R input.2).get i).2 := by
  funext j
  rw [word_eq_ofFn]
  simp only [wordVector,List.getElem?_ofFn,dif_pos j.isLt,Option.getD_some,ZMod.natCast_zmod_val,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact combination_eq_sum p _ j.val input.1

theorem wordVector_mem_span (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (input : List (Scalar p) × ScopedInstanceMachine.Data (D := D)) :
    wordVector p (columns w hm p input.2).length (word p w hm R input)∈
      Submodule.span (ZMod p) (PrimeAffineOutputMachine.directionWords p (directions p w hm R input.2)) := by
  rw [wordVector_eq_sum]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨_,List.get_mem _ i,rfl⟩

theorem quotient_solution (w : (Fin m → D) → D) (hm : 2 ≤ m) (hp : p∈primePalette w hm)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hgaussian : (ActiveMixedLinearOutputMachine.run w hm R raw).1=true) (parameters : List (Scalar p)) :
    assignmentFromValues w hm P hclosed hne
      (LinearProbeAssignmentMachine.values w hm R (probe p w hm R (parameters,raw),raw))∈
      (LinearQuotientMachine.quotientInstance w P).Solutions := by
  classical
  apply fromValues_solution_of_rows w hm P hclosed hne raw hraw hbound htables
  intro q
  letI : Fact q.val.Prime:=⟨primePalette_primes w hm q.property⟩
  have hspan:=PrimeAffineOutputMachine.actual_affine_span q.val
    (ActiveMixedLinearOutputMachine.block w hm R q raw).2
    (ActiveMixedLinearOutputMachine.block_spec w hm R raw q)
    (ActiveMixedLinearOutputMachine.block_point_success w hm R raw q hgaussian)
  change FiniteFieldPinMachine.solutionSet
    ((PrimeSparseMatrixMachine.equations q.val (ActiveLinearAffineOutputMachine.data w hm R q.val raw)).map
      (PrimeSparseMatrixMachine.vectorEquation q.val (columns w hm q.val raw)))=_ at hspan
  rw [hspan]
  have hpoint : wordVector q.val (ActiveLinearAffineOutputMachine.data w hm R q.val raw).1.length
      (ActiveMixedLinearOutputMachine.block w hm R q raw).2.1.2=
      wordVector q.val (columns w hm q.val raw).length (QuotientPointValueMachine.point w hm R q.val raw):=rfl
  rw [hpoint]
  change probeVector w hm P hclosed hne raw hraw R (probe p w hm R (parameters,raw)) q-_
    ∈Submodule.span (ZMod q.val) _
  have hprobe : probe p w hm R (parameters,raw)=LinearAffineProbeMachine.direction (⟨p,hp⟩ : primePalette w hm).val
      (0,word p w hm R (parameters,raw)):=rfl
  rw [hprobe,probeVector_direction]
  by_cases hq : q=⟨p,hp⟩
  · subst q
    rw [Pi.add_apply,Pi.single_eq_same,probeVector_base,add_sub_cancel_left]
    exact wordVector_mem_span p w hm R (parameters,raw)
  · rw [Pi.add_apply,Pi.single_eq_of_ne hq,add_zero,probeVector_base,sub_self]
    exact Submodule.zero_mem _

end ImpDichotomy.Complexity.LinearParameterFibreMachine
