import ImpDichotomy.Complexity.MachineFiniteSupports
import ImpDichotomy.Complexity.MachineSparseQueryLabels

/-! # Actual enumeration of all finite indicator coordinates

The degree and finite domain are fixed program parameters. Scope generation
is polynomial in the explicitly declared variables. Assignment words of each
of the finitely many possible scope sizes are fixed finite tables, ordered by
the same positional code as `finiteAssignmentIndex`, including a zero-sized
domain. The dynamic scope is paired with these words on stacks.
-/

namespace ImpDichotomy.Complexity.IndicatorCoordinateMachine

open Turing Computability MachineComposition Algorithm Reconstruction

variable {D : Type} [Fintype D] {k n : ℕ}

abbrev scopeEncoding := FiniteSupportMachine.encoding
abbrev valuesEncoding := LabeledPolynomialMachine.valuesEncoding (D := D)
abbrev wordsEncoding := FoldMachine.listEncoding (valuesEncoding (D := D))
abbrev coordinateEncoding := SparseQueryMachine.domainCoordinateEncoding (D := D)
abbrev outputEncoding := FoldMachine.listEncoding (coordinateEncoding (D := D))

def wordCatalogue (domain : D ≃ Fin k) (j : ℕ) : List (List D) :=
  List.ofFn (fun i : Fin (k^j) => List.ofFn (fun h : Fin j => domain.symm (finFunctionFinEquiv.symm i h)))

def assignmentWords (domain : D ≃ Fin k) : ℕ → ℕ → List (List D)
  | 0,length => if length=0 then wordCatalogue domain 0 else []
  | d+1,length => if length=d+1 then wordCatalogue domain (d+1) else assignmentWords domain d length

noncomputable def assignmentWordsComputableInPolyTime (domain : D ≃ Fin k) : (d : ℕ) →
    TM2ComputableInPolyTime finEncodingNatBool (wordsEncoding (D := D)) (assignmentWords domain d)
  | 0 => by
    have hzero := constantEncodedComputableInPolyTime finEncodingNatBool finEncodingNatBool 0
    have ht := MachineComposition.comp (fanoutComputableInPolyTime false
      (idComputableInPolyTime finEncodingNatBool) hzero) natEqualityComputableInPolyTime
    have hy := constantEncodedComputableInPolyTime finEncodingNatBool (wordsEncoding (D := D)) (wordCatalogue domain 0)
    have hn := constantEncodedComputableInPolyTime finEncodingNatBool (wordsEncoding (D := D)) []
    simpa only [Function.comp_def,assignmentWords,decide_eq_true_eq] using
      ConditionalMachine.branchComputableInPolyTime finEncodingNatBool (wordsEncoding (D := D)) false ht hy hn
  | d+1 => by
    have hnum := constantEncodedComputableInPolyTime finEncodingNatBool finEncodingNatBool (d+1)
    have ht := MachineComposition.comp (fanoutComputableInPolyTime false
      (idComputableInPolyTime finEncodingNatBool) hnum) natEqualityComputableInPolyTime
    have hy := constantEncodedComputableInPolyTime finEncodingNatBool (wordsEncoding (D := D)) (wordCatalogue domain (d+1))
    simpa only [Function.comp_def,assignmentWords,decide_eq_true_eq] using
      ConditionalMachine.branchComputableInPolyTime finEncodingNatBool (wordsEncoding (D := D)) false
        ht hy (assignmentWordsComputableInPolyTime domain d)

omit [Fintype D] in
theorem assignmentWords_of_le (domain : D ≃ Fin k) (d j : ℕ) (h:j≤d) :
    assignmentWords domain d j=wordCatalogue domain j := by
  induction d with
  | zero =>
    have hj : j=0 := by omega
    subst j
    rfl
  | succ d ih =>
    by_cases hj:j=d+1
    · subst j; simp only [assignmentWords,ite_true]
    · rw [assignmentWords,if_neg hj]
      exact ih (by omega)

def coordinatesForScope (domain : D ≃ Fin k) (d : ℕ) (scope : List ℕ) : List (SparseQueryMachine.DomainCoordinate D) :=
  (assignmentWords domain d scope.length).map (fun values => (scope,values))

noncomputable def coordinatesForScopeComputableInPolyTime (domain : D ≃ Fin k) (d : ℕ) :
    TM2ComputableInPolyTime scopeEncoding (outputEncoding (D := D)) (coordinatesForScope domain d) := by
  have hl := MachineComposition.comp (ListLengthMachine.computableInPolyTime finEncodingNatBool)
    (assignmentWordsComputableInPolyTime domain d)
  have hs := idComputableInPolyTime scopeEncoding
  have hpair := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator hl hs
  have hv := productFirstTotalComputableInPolyTime (valuesEncoding (D := D)) scopeEncoding
  have hsc := productSecondTotalComputableInPolyTime (valuesEncoding (D := D)) scopeEncoding
  have hp := fanoutComputableInPolyTime ProductMachine.Symbol.separator hsc hv
  have hm := encodedListMapWithContextComputableInPolyTime (valuesEncoding (D := D)) (coordinateEncoding (D := D))
    scopeEncoding (fun pair : List D × List ℕ => (pair.2,pair.1)) hp
  simpa only [Function.comp_def,coordinatesForScope] using MachineComposition.comp hpair hm

def coordinates (domain : D ≃ Fin k) (d : ℕ) (declarations : List Unit) : List (SparseQueryMachine.DomainCoordinate D) :=
  (FiniteSupportMachine.fromDeclarations d declarations).flatMap (coordinatesForScope domain d)

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (d : ℕ) :
    TM2ComputableInPolyTime UnitVectorMachine.columnsEncoding (outputEncoding (D := D)) (coordinates domain d) := by
  have hm := ListFlattenMachine.flatMapComputableInPolyTime scopeEncoding (coordinateEncoding (D := D))
    (coordinatesForScope domain d) (coordinatesForScopeComputableInPolyTime domain d)
  simpa only [Function.comp_def,coordinates] using MachineComposition.comp
    (FiniteSupportMachine.fromDeclarationsComputableInPolyTime d) hm

omit [Fintype D] in
theorem coordinatesForScope_exact (domain : D ≃ Fin k) {d : ℕ} (S : SmallSupport (Fin n) d) :
    coordinatesForScope domain d (SparseQueryMachine.supportData S.val) =
      (List.ofFn (fun i : Fin (k^S.val.card) =>
        (⟨S,(finiteAssignmentIndex domain S.val).symm i⟩ : IndicatorCoordinate (Fin n) D d))).map
        (fun c => SparseQueryMachine.domainCoordinateData c.1 c.2) := by
  unfold coordinatesForScope
  have hl : (SparseQueryMachine.supportData S.val).length=S.val.card := by simp [SparseQueryMachine.supportData]
  rw [hl,assignmentWords_of_le domain d S.val.card S.property]
  unfold wordCatalogue
  rw [List.map_ofFn,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp [SparseQueryMachine.domainCoordinateData,finiteAssignmentIndex,Equiv.arrowCongr]

omit [Fintype D] in
theorem indicatorCoordinateCandidates_nodup (domain : D ≃ Fin k) (d : ℕ) :
    (indicatorCoordinateCandidates (n := n) domain d).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro S _
    apply List.nodup_ofFn_ofInjective
    intro i j h
    have hv : (finiteAssignmentIndex domain S.val).symm i=(finiteAssignmentIndex domain S.val).symm j := by
      simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using h
    exact (finiteAssignmentIndex domain S.val).symm.injective hv
  · apply (finiteSupports_nodup n d).imp
    intro S T hST c hS hT
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hS
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hT
    exact hST (congrArg Sigma.fst hj).symm

omit [Fintype D] in
theorem coordinates_replicate (domain : D ≃ Fin k) (n d : ℕ) :
    coordinates domain d (List.replicate n ())=SparseQueryMachine.domainCoordinateArray (n := n) domain d := by
  letI := indexedDomainDecidableEq domain
  rw [coordinates,FiniteSupportMachine.fromDeclarations_replicate,List.flatMap_map]
  unfold SparseQueryMachine.domainCoordinateArray finiteIndicatorCoordinates
  rw [List.dedup_eq_self.mpr (indicatorCoordinateCandidates_nodup domain d)]
  unfold indicatorCoordinateCandidates
  rw [List.map_flatMap]
  congr 1
  funext S
  exact coordinatesForScope_exact domain S

end ImpDichotomy.Complexity.IndicatorCoordinateMachine
