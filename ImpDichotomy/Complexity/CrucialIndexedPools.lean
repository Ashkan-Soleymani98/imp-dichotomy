import ImpDichotomy.Complexity.CrucialRepresentativeNative
import ImpDichotomy.Complexity.AllWeakeningPoolNative

/-!
# Indexed correspondence for the actual emitted weakening pool

The proof index names the original emitted list position. No semantic
choice replaces any row, and the initial machine mask is literally the
all-enabled indexed pool, including duplicates and nullaries.
-/

namespace ImpDichotomy.Complexity.CrucialMaskMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def indexedRaw (typed : List (CSP.ScopedConstraint (Fin n) D))
    (raws : List (Clause (D := D))) (h : List.Forall₂ ScopedTableMachine.Represents typed raws)
    (i : Fin typed.length) : Clause (D := D) :=
  raws.get ⟨i.val,by rw [←h.length_eq]; exact i.isLt⟩

theorem indexedRaw_represents (typed : List (CSP.ScopedConstraint (Fin n) D))
    (raws : List (Clause (D := D))) (h : List.Forall₂ ScopedTableMachine.Represents typed raws)
    (i : Fin typed.length) : ScopedTableMachine.Represents (typed.get i) (indexedRaw typed raws h i) :=
  h.get i.isLt _

theorem indexedRaw_ofFn (typed : List (CSP.ScopedConstraint (Fin n) D))
    (raws : List (Clause (D := D))) (h : List.Forall₂ ScopedTableMachine.Represents typed raws) :
    List.ofFn (indexedRaw typed raws h)=raws := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using h.length_eq
  · intro i hi hj
    simp only [List.getElem_ofFn,indexedRaw,List.get_eq_getElem]

theorem indexedRaw_initialMask (typed : List (CSP.ScopedConstraint (Fin n) D))
    (raws : List (Clause (D := D))) (h : List.Forall₂ ScopedTableMachine.Represents typed raws) :
    pack (fun _ => true) (indexedRaw typed raws h)=raws.map (fun c => (true,c)) := by
  change List.ofFn ((fun c => (true,c)) ∘ indexedRaw typed raws h)=_
  rw [←List.map_ofFn,indexedRaw_ofFn]

end ImpDichotomy.Complexity.CrucialMaskMachine

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Algorithm Algebra CSP.ScopedInstance CrucialMaskMachine CSP.Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ} {w : (Fin r → D) → D}

noncomputable def indexedAvailable (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    Fin (poolInstance w P hcard P.domains).constraints.length → Clause (D := D) :=
  indexedRaw _ _ (poolInstance_represents (w := w) P hcard raw hraw).2.2

theorem indexedAvailable_represents (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (i : Fin (poolInstance w P hcard P.domains).constraints.length) :
    ScopedTableMachine.Represents ((poolInstance w P hcard P.domains).constraints.get i)
      (indexedAvailable (w := w) P hcard raw hraw i) :=
  indexedRaw_represents _ _ _ i

theorem setup_indexedAvailable (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (probes : List (CrucialFibreCoverageMachine.Probe (D := D))) :
    MaximalCrucialQueryMachine.setup (R := R) w (probes,raw)=
      ((probes,raw),pack (fun _ => true) (indexedAvailable (w := w) P hcard raw hraw)) := by
  change ((probes,raw),(available (R := R) w raw).map (fun c => (true,c)))=_
  exact congrArg (fun state => ((probes,raw),state))
    (indexedRaw_initialMask _ _ (poolInstance_represents (w := w) P hcard raw hraw).2.2).symm

theorem indexedAvailable_poolLe (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    CrucialMaskMachine.poolLe (List.ofFn P.domains) (indexedAvailable (w := w) P hcard raw hraw)=
      NativeWeakeningPools.poolLe ((poolInstance w P hcard P.domains).domainSystem ⟨P.domains,hclosed⟩).constraint :=
  CrucialRepresentativeMachine.poolLe_eq_nativePoolLe P.vars P.domains (fun x => hne x.val x.property)
    (poolInstance w P hcard P.domains).constraints.get
    (fun i => (poolInstance w P hcard P.domains).scopes_subset _ (List.get_mem _ i))
    (indexedAvailable (w := w) P hcard raw hraw) (indexedAvailable_represents P hcard raw hraw)

end ImpDichotomy.Complexity.LocalWeakeningMachine
