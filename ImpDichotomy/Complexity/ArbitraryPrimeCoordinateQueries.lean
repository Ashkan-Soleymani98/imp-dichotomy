import ImpDichotomy.Complexity.PrimeSelectedCoordinateQueries
import ImpDichotomy.Complexity.PartialCoordinatePinAlgebras

/-!
# Arbitrary prime-coordinate tuples in the actual partial-pin program

The queried coordinates may repeat, and the supplied field values need
not extend to one global tuple. Every list position imposes its own literal
coordinate equality; contradictory duplicate positions therefore reject.
-/

namespace ImpDichotomy.Complexity.PartialCoordinatePinDictionary

open Algebra LinearKernelWitnessCatalogue CSP

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem accepts_own_cast (w : (Fin m → D) → D) (hm : 2 ≤ m) (S : GoodSubset w)
    (a : (S.val : Set D)) (j : Fin (witness w hm S).dimension) (p : ℕ)
    (hp : (witness w hm S).prime j = p) (value : ZMod p) :
    accepts w hm (S.val,(a.val,(p,(j.val,value.val)))) = true ↔
      PrimeAffine.primeCastHom hp ((witness w hm S).equiv (codeValue w S a) j) = value := by
  subst p
  exact accepts_own_value w hm S a j value

end ImpDichotomy.Complexity.PartialCoordinatePinDictionary

namespace ImpDichotomy.Complexity.SelectedCoordinatePins

open Algebra CSP CSP.ScopedInstance CSP.HeterogeneousAffine
open LinearEquationDictionary LinearSolutionImage PartialCoordinatePinMachine PartialCoordinatePinDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n N R : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (p : ℕ) [Fact p.Prime]

noncomputable def primeCoordinateValue
    (a : ∀ x : P.vars,(P.domains x.val : Set D))
    (z : PrimeCoordinate w hm P hclosed hne p) : ZMod p :=
  PrimeAffine.primeCastHom z.property
    ((variableWitness w hm P hclosed hne z.val.1).equiv
      (codeMap w P hclosed z.val.1 (a z.val.1)) z.val.2)

def namedValues (coordinates : Fin N → PrimeCoordinate w hm P hclosed hne p)
    (values : Fin N → ZMod p) : List (PrimeCoordinatePinMachine.FieldPin p) :=
  List.ofFn (fun i => (((coordinates i).val.1.val.val,(coordinates i).val.2.val),values i))

omit [Fact p.Prime] in
theorem respects_namedValues_iff
    (coordinates : Fin N → PrimeCoordinate w hm P hclosed hne p) (values : Fin N → ZMod p)
    (a : ∀ x : P.vars,(P.domains x.val : Set D)) :
    (∀ x : P.vars,(a x).val ∈ profile w hm P
      (PrimeCoordinatePinMachine.pins p (namedValues w hm P hclosed hne p coordinates values)) x.val) ↔
      ∀ i,primeCoordinateValue w hm P hclosed hne p a (coordinates i) = values i := by
  rw [namedValues,PrimeCoordinatePinMachine.pins_ofFn]
  constructor
  · intro h i
    have htest := ((mem_profile_declared w hm P _ (coordinates i).val.1 _).mp
      (h (coordinates i).val.1)).2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩) rfl
    exact (accepts_own_cast w hm (variableSubset w P hclosed hne (coordinates i).val.1)
      (a (coordinates i).val.1) (coordinates i).val.2 p (coordinates i).property (values i)).mp htest
  · intro h x
    apply (mem_profile_declared w hm P _ x _).mpr
    refine ⟨(a x).property,?_⟩
    intro pin hpin hname
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hpin
    have hx : (coordinates i).val.1 = x := Subtype.ext (Fin.ext hname)
    subst x
    exact (accepts_own_cast w hm (variableSubset w P hclosed hne (coordinates i).val.1)
      (a (coordinates i).val.1) (coordinates i).val.2 p (coordinates i).property (values i)).mpr (h i)

omit [Fact p.Prime] in
theorem namedValues_satisfiable_iff
    (coordinates : Fin N → PrimeCoordinate w hm P hclosed hne p) (values : Fin N → ZMod p) :
    (P.withDomains (profile w hm P
      (PrimeCoordinatePinMachine.pins p (namedValues w hm P hclosed hne p coordinates values)))).Solutions.Nonempty ↔
      ∃ (φ : P.vars → D) (hφ : φ ∈ P.Solutions),∀ i,
        primeCoordinateValue w hm P hclosed hne p (fun x => ⟨φ x,hφ.1 x⟩) (coordinates i) = values i := by
  constructor
  · rintro ⟨φ,hφ⟩
    have hold := P.withDomains_solution _ (profile_subset w hm P _) hφ
    exact ⟨φ,hold,(respects_namedValues_iff w hm P hclosed hne p coordinates values
      (fun x => ⟨φ x,hold.1 x⟩)).mp hφ.1⟩
  · rintro ⟨φ,hφ,hvalues⟩
    exact ⟨φ,(respects_namedValues_iff w hm P hclosed hne p coordinates values
      (fun x => ⟨φ x,hφ.1 x⟩)).mpr hvalues,hφ.2⟩

omit [Fact p.Prime] in
theorem arbitrary_primeQuery_correct
    (hcard : P.BoundedArity R)
    (htables : ∀ C ∈ P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope → D)))
    (hw : IsIdempotent w) (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented) (hnl : ¬P.IsLinked)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (coordinates : Fin N → PrimeCoordinate w hm P hclosed hne p) (values : Fin N → ZMod p)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    NonlinkedPartialCoordinateMachine.primeQuery p w hm solve
      (namedValues w hm P hclosed hne p coordinates values,raw) = true ↔
      ∃ (φ : P.vars → D) (hφ : φ ∈ P.Solutions),∀ i,
        primeCoordinateValue w hm P hclosed hne p (fun x => ⟨φ x,hφ.1 x⟩) (coordinates i) = values i := by
  exact (NonlinkedPartialCoordinateMachine.query_correct_all_pins w hm P hcard hclosed htables
    hw hcycle hnf hnl raw hraw _ solve hIH).trans
      (namedValues_satisfiable_iff w hm P hclosed hne p coordinates values)

end ImpDichotomy.Complexity.SelectedCoordinatePins
