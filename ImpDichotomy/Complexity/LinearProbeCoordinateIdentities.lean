import ImpDichotomy.Complexity.LinearSolutionImage

/-! # Literal coordinate words of base and single-direction probes -/

namespace ImpDichotomy.Complexity.LinearSolutionImage

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open LinearAffineProbeMachine (Probe)

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

variable (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)

local instance primeFact (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

noncomputable def probeVector (R : ℕ) (t : Probe) : Space w hm raw :=
  coordinates w hm P hclosed hne raw hraw
    (fromValues w hm P hclosed hne (LinearProbeAssignmentMachine.values w hm R (t,raw)))

def wordVector (p k : ℕ) (word : List ℕ) : Fin k → ZMod p := fun i => (word[i.val]?.getD 0 : ℕ)

theorem probeVector_apply (R : ℕ) (t : Probe) (q : primePalette w hm)
    (i : Fin (columns w hm q.val raw).length) :
    probeVector w hm P hclosed hne raw hraw R t q i=
      (LinearAffineProbeMachine.value w hm R q.val ((columns w hm q.val raw).get i,(t,raw)) : ZMod q.val) := by
  letI : Fact q.val.Prime:=⟨primePalette_primes w hm q.property⟩
  rw [probeVector,coordinates_fromValues,LinearProbeAssignmentMachine.values_at_prime w hm R q.val q.property]

theorem probeVector_base (R : ℕ) (q : primePalette w hm) :
    probeVector w hm P hclosed hne raw hraw R LinearAffineProbeMachine.base q=
      wordVector q.val (columns w hm q.val raw).length (QuotientPointValueMachine.point w hm R q.val raw) := by
  letI : Fact q.val.Prime:=⟨primePalette_primes w hm q.property⟩
  funext i
  rw [probeVector_apply,LinearAffineProbeMachine.value_base,QuotientPointValueMachine.value_get w hm R q.val raw
    (columns_nodup_represents w hm q.val P raw hraw) i]
  rfl

theorem probeVector_direction (R : ℕ) (q : primePalette w hm) (row : ℕ × List ℕ) :
    probeVector w hm P hclosed hne raw hraw R (LinearAffineProbeMachine.direction q.val row)=
      probeVector w hm P hclosed hne raw hraw R LinearAffineProbeMachine.base+
        Pi.single q (wordVector q.val (columns w hm q.val raw).length row.2) := by
  classical
  funext r i
  letI : Fact r.val.Prime:=⟨primePalette_primes w hm r.property⟩
  by_cases hr : r=q
  · subst r
    rw [Pi.add_apply,Pi.single_eq_same,Pi.add_apply,probeVector_apply]
    simp only [LinearAffineProbeMachine.value,ZMod.natCast_zmod_val]
    rw [LinearAffineProbeMachine.displacement_get w hm q.val raw
      (columns_nodup_represents w hm q.val P raw hraw) row i]
    rw [probeVector_base]
    rw [QuotientPointValueMachine.value_get w hm R q.val raw
      (columns_nodup_represents w hm q.val P raw hraw) i]
    rfl
  · have hqr : q.val≠r.val:=fun h => hr (Subtype.ext h.symm)
    rw [Pi.add_apply,Pi.single_eq_of_ne hr,add_zero,probeVector_apply,
      LinearAffineProbeMachine.value_other w hm R r.val q.val raw row _ hqr,
      probeVector_apply,LinearAffineProbeMachine.value_base]

theorem fromValues_extend (a : Classes w P) :
    fromValues w hm P hclosed hne
      (extendAssignment w hm P hclosed hne (fun x => (a x).val) (fun x => (a x).property))=a := by
  funext x
  apply (variableWitness w hm P hclosed hne x).equiv.injective
  rw [fromValues,valueAtVariable,Equiv.apply_symm_apply]
  funext j
  exact extendAssignment_agrees w hm P hclosed hne (fun x => (a x).val) (fun x => (a x).property)
    x (variableSubset w P hclosed hne x) rfl j

theorem coordinates_extend (a : Classes w P) (q : primePalette w hm)
    (i : Fin (columns w hm q.val raw).length) :
    coordinates w hm P hclosed hne raw hraw a q i=
      extendAssignment w hm P hclosed hne (fun x => (a x).val) (fun x => (a x).property)
        q.val ((columns w hm q.val raw).get i) := by
  calc
    _=coordinates w hm P hclosed hne raw hraw
        (fromValues w hm P hclosed hne
          (extendAssignment w hm P hclosed hne (fun x => (a x).val) (fun x => (a x).property))) q i := by
      rw [fromValues_extend]
    _=_:=coordinates_fromValues w hm P hclosed hne raw hraw _ q i

end ImpDichotomy.Complexity.LinearSolutionImage
