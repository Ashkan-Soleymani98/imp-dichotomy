import ImpDichotomy.Algorithm.ExecutablePairEquations
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Concrete indices for scopes and local assignments on `Fin n`

Merge sorting a supplied scope produces its ordered coordinate list. List
`idxOf` and `get` give the scope equivalence, and explicit positional coding
gives the local-assignment equivalence. A supplied domain equivalence supplies
all domain enumeration and equality data. No classical finite enumeration,
quotient component numbering, or arbitrary scope bijection remains in the
local-equation constructor. Binary machine time is still a separate obligation.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction
open scoped BigOperators

variable {n k : ℕ} {D : Type}

/-- The actual ordered coordinates of a scope, as elements of that scope. -/
def finiteScopeEnumeration (S : Finset (Fin n)) : List S :=
  (S.sort (· ≤ ·)).attach.map (fun x => ⟨x.val, (Finset.mem_sort (· ≤ ·)).mp x.property⟩)

theorem finiteScopeEnumeration_length (S : Finset (Fin n)) :
    (finiteScopeEnumeration S).length = S.card := by
  simp [finiteScopeEnumeration]

theorem finiteScopeEnumeration_nodup (S : Finset (Fin n)) :
    (finiteScopeEnumeration S).Nodup := by
  apply List.Nodup.map ?_ ((Finset.sort_nodup (· ≤ ·) S).attach)
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : S => z.val) h

theorem finiteScopeEnumeration_complete (S : Finset (Fin n)) (x : S) :
    x ∈ finiteScopeEnumeration S := by
  apply List.mem_map.mpr
  refine ⟨⟨x.val, (Finset.mem_sort (· ≤ ·)).mpr x.property⟩, by simp, ?_⟩
  exact Subtype.ext rfl

/-- `get` decodes and `idxOf` encodes coordinates in the sorted scope list. -/
def finiteScopeIndex (S : Finset (Fin n)) : S ≃ Fin S.card :=
  (List.Nodup.getEquivOfForallMemList (finiteScopeEnumeration S)
    (finiteScopeEnumeration_nodup S) (finiteScopeEnumeration_complete S)).symm.trans
    (finCongr (finiteScopeEnumeration_length S))

/-- Explicit positional coding of local functions, using the supplied domain
codes as digits in base `k`. Its inverse extracts those same digits. -/
def finiteAssignmentIndex (domain : D ≃ Fin k) (S : Finset (Fin n)) :
    (S → D) ≃ Fin (k ^ S.card) :=
  (Equiv.arrowCongr (finiteScopeIndex S) domain).trans finFunctionFinEquiv

theorem finiteAssignmentIndex_value (domain : D ≃ Fin k) (S : Finset (Fin n)) (a : S → D) :
    (finiteAssignmentIndex domain S a).val =
      ∑ i : Fin S.card, (domain (a ((finiteScopeIndex S).symm i))).val * k ^ i.val :=
  finFunctionFinEquiv_apply _

def finiteDomainAlphabet (domain : D ≃ Fin k) : List D := List.ofFn domain.symm

@[simp]
theorem finiteDomainAlphabet_length (domain : D ≃ Fin k) : (finiteDomainAlphabet domain).length = k := by
  simp [finiteDomainAlphabet]

theorem finiteDomainAlphabet_complete (domain : D ≃ Fin k) (a : D) :
    a ∈ finiteDomainAlphabet domain := List.mem_ofFn.mpr ⟨domain a, domain.symm_apply_apply a⟩

theorem finiteDomainAlphabet_nodup (domain : D ≃ Fin k) : (finiteDomainAlphabet domain).Nodup :=
  List.nodup_ofFn_ofInjective domain.symm.injective

/-- Finite-domain data are transported from the actual supplied numeric codes. -/
def indexedDomainFintype (domain : D ≃ Fin k) : Fintype D := Fintype.ofEquiv (Fin k) domain.symm

def indexedDomainDecidableEq (domain : D ≃ Fin k) : DecidableEq D :=
  fun a b => decidable_of_iff (domain a = domain b) domain.injective.eq_iff

theorem indexedDomainFintype_card (domain : D ≃ Fin k) :
    @Fintype.card D (indexedDomainFintype domain) = k := by
  letI := indexedDomainFintype domain
  simpa using Fintype.card_congr domain

section ExistingFintype

variable [Fintype D]

theorem domainIndex_card (domain : D ≃ Fin k) : Fintype.card D = k := by
  simpa using Fintype.card_congr domain

/-- Supply the exact indices required by the local equation constructor from
only the fixed domain code and numbered input-variable type. -/
def finitePairEquationIndices (domain : D ≃ Fin k) (d : ℕ) : PairEquationIndices (Fin n) D d where
  scopeIndex S := finiteScopeIndex S.val
  assignmentIndex S := (finiteAssignmentIndex domain S.val).trans
    (finCongr (congrArg (fun z => z ^ S.val.card) (domainIndex_card domain).symm))

end ExistingFintype

/-- Local component equations on an actual numbered instance, without any
supplied scope or assignment bijections. The domain alphabet and equality
decisions are generated from the fixed domain code. -/
def finiteLocalEquationData {Γ : Language D} (domain : D ≃ Fin k) (d : ℕ)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins) :
    LocalEquationData d P.Solutions := by
  letI := indexedDomainFintype domain
  letI := indexedDomainDecidableEq domain
  exact executableLocalEquationData d P (finiteDomainAlphabet domain)
    (finiteDomainAlphabet_complete domain) oracle horacle (finitePairEquationIndices domain d)

theorem finiteLocalEquationData_correct {Γ : Language D} (domain : D ≃ Fin k) (d : ℕ)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    (S T : SmallSupport (Fin n) d) (v : IndicatorBlock D S × IndicatorBlock D T) :
    (finiteLocalEquationData domain d P oracle horacle).equations S T v = 0 ↔
      v ∈ pairSpace d P.Solutions S T :=
  (finiteLocalEquationData domain d P oracle horacle).correct S T v

theorem finiteLocalEquationData_rowCount_le {Γ : Language D} (domain : D ≃ Fin k) (d : ℕ)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    (S T : SmallSupport (Fin n) d) :
    (finiteLocalEquationData domain d P oracle horacle).rowCount S T ≤ k ^ S.val.card + k ^ T.val.card := by
  letI := indexedDomainFintype domain
  letI := indexedDomainDecidableEq domain
  have h := executableLocalEquationData_rowCount_le d P (finiteDomainAlphabet domain)
    (finiteDomainAlphabet_complete domain) oracle horacle (finitePairEquationIndices domain d) S T
  simpa only [indexedDomainFintype_card] using h

theorem finiteProjectionPair_queryCount (domain : D ≃ Fin k)
    (oracle : List (Fin n × D) → Bool) (S T : Finset (Fin n)) :
    letI := indexedDomainDecidableEq domain
    (pairEdgeTable (finiteDomainAlphabet domain) oracle S T (finiteScopeIndex S) (finiteScopeIndex T)).oracleCalls =
      k ^ (S.card + T.card) := by
  letI := indexedDomainDecidableEq domain
  rw [pairEdgeTable_calls, finiteDomainAlphabet_length]

end ImpDichotomy.Algorithm
