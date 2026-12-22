import ImpDichotomy.Complexity.MachineActiveLinearAffineOutputs
import ImpDichotomy.Complexity.ActiveLinearCoordinateLinearEquivalence
import ImpDichotomy.Complexity.MachineMixedPrimeAffineOutputs

/-!
# Guarded mixed-prime affine outputs on the true active quotient coordinates

Each prime block receives its own exact declaration list. The coordinate
equivalence identifies those arrays with the literal prime factors of the
current quotient witnesses, so reindexing does not discard free padding.
-/

namespace ImpDichotomy.Complexity.ActiveMixedLinearOutputMachine

open Turing Computability MachineComposition Algebra CSP LinearEquationDictionary IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

noncomputable def block (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (q : primePalette w hm) :
    ScopedInstanceMachine.Data (D := D) → MixedPrimeAffineOutputMachine.Block := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  exact ActiveLinearAffineOutputMachine.output w hm R q.val

noncomputable def gaussianBlock (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (q : primePalette w hm) :
    ScopedInstanceMachine.Data (D := D) → Bool := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  exact ActiveLinearAffineOutputMachine.gaussian w hm R q.val

noncomputable def blockFunctions (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :=
  (primePalette w hm).attach.toList.map (block w hm R)
noncomputable def gaussianFunctions (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :=
  (primePalette w hm).attach.toList.map (gaussianBlock w hm R)

noncomputable def allGaussian (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : Bool :=
  EncodedFiniteConjunctionMachine.run (gaussianFunctions w hm R) raw

noncomputable def blocks (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : List MixedPrimeAffineOutputMachine.Block :=
  EncodedFiniteFamilyMachine.run (blockFunctions w hm R) raw

noncomputable def allGaussianComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool (allGaussian w hm R) := by
  have hfs : ∀ f∈gaussianFunctions w hm R,Nonempty (TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool f) := by
    intro f hf
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp hf
    letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
    exact ⟨ActiveLinearAffineOutputMachine.gaussianComputableInPolyTime w hm R q.val⟩
  exact EncodedFiniteConjunctionMachine.computableInPolyTime _ ProductMachine.Symbol.separator _
    (fun f hf => Classical.choice (hfs f hf))

noncomputable def blocksComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) MixedPrimeAffineOutputMachine.blocksEncoding (blocks w hm R) := by
  have hfs : ∀ f∈blockFunctions w hm R,Nonempty (TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) PrimeAffineOutputMachine.taggedEncoding f) := by
    intro f hf
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp hf
    letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
    exact ⟨ActiveLinearAffineOutputMachine.computableInPolyTime w hm R q.val⟩
  exact EncodedFiniteFamilyMachine.computableInPolyTime _ _ ProductMachine.Symbol.separator _
    (fun f hf => Classical.choice (hfs f hf))

noncomputable def run (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : Bool × List MixedPrimeAffineOutputMachine.Block :=
  (LinearEquationTemplateMachine.feasible raw && allGaussian w hm R raw,blocks w hm R raw)

noncomputable def computableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) MixedPrimeAffineOutputMachine.resultEncoding (run w hm R) := by
  have hg:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    LinearEquationTemplateMachine.feasibleComputableInPolyTime (allGaussianComputableInPolyTime w hm R)) BooleanListMachine.andComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hg (blocksComputableInPolyTime w hm R)

theorem allGaussian_eq_true_iff (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    allGaussian w hm R raw=true ↔ ∀ q : primePalette w hm,gaussianBlock w hm R q raw=true := by
  rw [allGaussian,EncodedFiniteConjunctionMachine.run_eq_true_iff]
  simp only [gaussianFunctions,List.forall_mem_map,Finset.mem_toList,Finset.mem_attach,true_implies]

private theorem holds_at_prime (p : ℕ) [Fact p.Prime] (e : Equation) (he : e.1=p)
    (values : ∀ p : ℕ,ℕ → ZMod p) : e.Holds values ↔ PrimeSparseMatrixMachine.SparseHolds p e (values p) := by
  rcases e with ⟨q,b,terms⟩
  dsimp only at he
  subst p
  rfl

theorem allGaussian_correct (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    allGaussian w hm R raw=true ↔ ∃ values : ∀ p : ℕ,ℕ → ZMod p,
      ∀ e∈(program w hm R raw).2.2,e.Holds values := by
  rw [allGaussian_eq_true_iff]
  constructor
  · intro hblocks
    have hex (q : primePalette w hm) : ∃ values : ℕ → ZMod q.val,
        ∀ e∈(program w hm R raw).2.2,e.1=q.val →
          @PrimeSparseMatrixMachine.SparseHolds q.val ⟨primePalette_primes w hm q.property⟩ e values := by
      letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
      exact (ActiveLinearAffineOutputMachine.gaussian_correct w hm q.val P hclosed hne hbound raw hraw).mp (hblocks q)
    choose values hvalues using hex
    let allValues : ∀ p : ℕ,ℕ → ZMod p := fun p => if h : p∈primePalette w hm then values ⟨p,h⟩ else fun _ => 0
    refine ⟨allValues,?_⟩
    intro e he
    have hmem:=program_primes w hm raw e he
    letI : Fact e.1.Prime := ⟨primePalette_primes w hm hmem⟩
    apply (holds_at_prime e.1 e rfl allValues).mpr
    change PrimeSparseMatrixMachine.SparseHolds e.1 e (if h : e.1∈primePalette w hm then values ⟨e.1,h⟩ else fun _ => 0)
    rw [dif_pos hmem]
    exact hvalues ⟨e.1,hmem⟩ e he rfl
  · rintro ⟨values,hvalues⟩ q
    letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
    apply (ActiveLinearAffineOutputMachine.gaussian_correct w hm q.val P hclosed hne hbound raw hraw).mpr
    exact ⟨values q.val,fun e he heq => (holds_at_prime q.val e heq values).mp (hvalues e he)⟩

theorem success_iff (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    (run w hm R raw).1=true ↔ (LinearQuotientMachine.quotientInstance w P).Solutions.Nonempty := by
  rw [run,Bool.and_eq_true]
  constructor
  · rintro ⟨hf,hg⟩
    have hne:=(feasible_represents P raw hraw).mp hf
    exact (program_correct w hm P hclosed hbound htables raw hraw).mpr
      ⟨hf,(allGaussian_correct w hm P hclosed hne hbound raw hraw).mp hg⟩
  · intro hsat
    obtain ⟨hf,hvalues⟩:=(program_correct w hm P hclosed hbound htables raw hraw).mp hsat
    have hne:=(feasible_represents P raw hraw).mp hf
    exact ⟨hf,(allGaussian_correct w hm P hclosed hne hbound raw hraw).mpr hvalues⟩

theorem block_spec (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (q : primePalette w hm) :
    letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
    FiniteFieldBasisMachine.AffineOutputSpec
      ((PrimeSparseMatrixMachine.equations q.val (ActiveLinearAffineOutputMachine.data w hm R q.val raw)).map
        (PrimeSparseMatrixMachine.vectorEquation q.val (ActiveLinearAffineOutputMachine.data w hm R q.val raw).1))
      (PrimeAffineOutputMachine.decodeOutput q.val (block w hm R q raw).2) := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  exact ActiveLinearAffineOutputMachine.output_spec w hm R q.val raw

theorem block_mem (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (q : primePalette w hm) : block w hm R q raw∈(run w hm R raw).2 := by
  exact List.mem_map.mpr ⟨block w hm R q,List.mem_map.mpr ⟨q,Finset.mem_toList.mpr (Finset.mem_attach _ _),rfl⟩,rfl⟩

theorem block_count (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : (run w hm R raw).2.length=(primePalette w hm).card := by
  simp only [run,blocks,blockFunctions,EncodedFiniteFamilyMachine.run,List.length_map,Finset.length_toList,Finset.card_attach]

theorem block_direction_count (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (q : primePalette w hm) :
    (block w hm R q raw).2.2.length≤(ActiveLinearCoordinateMachine.columns w hm q.val raw).length := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  obtain ⟨indices,directions,hout,_,_,_,hcount,_,_⟩:=block_spec w hm R raw q
  have hlen:=congrArg List.length hout
  simp only [PrimeAffineOutputMachine.decodeOutput,List.length_map] at hlen
  rw [hlen]
  exact hcount

theorem block_point_success (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (q : primePalette w hm) (h : (run w hm R raw).1=true) :
    (block w hm R q raw).2.1.1=true := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  have hh:=h
  simp only [run,Bool.and_eq_true] at hh
  have hg:=(allGaussian_eq_true_iff w hm R raw).mp hh.2 q
  have hs:=(PrimeSparseMatrixMachine.solve_eq_true_iff_matrix q.val
    (ActiveLinearAffineOutputMachine.data w hm R q.val raw)).mp hg
  change (PrimeAffineOutputMachine.encodeOutput q.val
    (PrimeAffineOutputMachine.fieldOutput q.val (ActiveLinearAffineOutputMachine.data w hm R q.val raw))).1.1=true
  simp only [PrimeAffineOutputMachine.encodeOutput]
  rw [PrimeAffineOutputMachine.fieldOutput_canonical]
  exact (FiniteFieldPinMachine.findSolution_eq_true_iff _).mpr hs

end ImpDichotomy.Complexity.ActiveMixedLinearOutputMachine
