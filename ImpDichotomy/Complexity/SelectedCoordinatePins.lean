import ImpDichotomy.Complexity.PartialCoordinatePinCorrectness
import ImpDichotomy.CSP.QuotientPinClosure

/-!+# Selected-coordinate semantics of the binary pin writer

The explicit binary pin list uses original variable names and the local
coordinates of the actual fixed kernel-code witnesses. Its mathematical
enumeration below also connects the existing heterogeneous flattening;
the writer itself consumes the explicit list and needs no global numbering
algorithm.
-/

namespace ImpDichotomy.Complexity.SelectedCoordinatePins

open Algebra CSP CSP.ScopedInstance CSP.HeterogeneousAffine
open LinearKernelWitnessCatalogue LinearEquationDictionary LinearSolutionImage
open PartialCoordinatePinDictionary PartialCoordinatePinMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)

def closedDomains : ClosedDomains (X := P.vars) w :=
  ⟨fun x => P.domains x.val,fun x => hclosed x.val⟩

noncomputable def localPin (x : P.vars) (j : Fin (variableWitness w hm P hclosed hne x).dimension)
    (value : ZMod ((variableWitness w hm P hclosed hne x).prime j)) : Pin :=
  (x.val.val,((variableWitness w hm P hclosed hne x).prime j,(j.val,value.val)))

noncomputable def pins
    (selected : ∀ x : P.vars,Finset (Fin (variableWitness w hm P hclosed hne x).dimension))
    (values : ∀ x : P.vars,∀ j : Fin (variableWitness w hm P hclosed hne x).dimension,
      ZMod ((variableWitness w hm P hclosed hne x).prime j)) : List Pin := by
  classical
  exact (Finset.univ : Finset P.vars).toList.flatMap (fun x =>
    (selected x).toList.map (fun j => localPin w hm P hclosed hne x j (values x j)))

theorem localPin_mem
    (selected : ∀ x : P.vars,Finset (Fin (variableWitness w hm P hclosed hne x).dimension))
    (values : ∀ x : P.vars,∀ j : Fin (variableWitness w hm P hclosed hne x).dimension,
      ZMod ((variableWitness w hm P hclosed hne x).prime j))
    (x : P.vars) (j : Fin (variableWitness w hm P hclosed hne x).dimension) (hj : j ∈ selected x) :
    localPin w hm P hclosed hne x j (values x j) ∈ pins w hm P hclosed hne selected values := by
  classical
  exact List.mem_flatMap.mpr ⟨x,by simp,
    List.mem_map.mpr ⟨j,Finset.mem_toList.mpr hj,rfl⟩⟩

theorem mem_filter_pins
    (selected : ∀ x : P.vars,Finset (Fin (variableWitness w hm P hclosed hne x).dimension))
    (values : ∀ x : P.vars,∀ j : Fin (variableWitness w hm P hclosed hne x).dimension,
      ZMod ((variableWitness w hm P hclosed hne x).prime j))
    (x : P.vars) (a : (P.domains x.val : Set D)) :
    a.val ∈ filterDomain w hm (P.domains x.val,(x.val.val,pins w hm P hclosed hne selected values)) ↔
      ∀ j ∈ selected x,(variableWitness w hm P hclosed hne x).equiv (codeMap w P hclosed x a) j = values x j := by
  classical
  rw [mem_filterDomain]
  constructor
  · intro h j hj
    have htest := h.2 _ (localPin_mem w hm P hclosed hne selected values x j hj) rfl
    exact (accepts_own_value w hm (variableSubset w P hclosed hne x) a j (values x j)).mp htest
  · intro h
    refine ⟨a.property,?_⟩
    intro pin hpin hname
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hpin
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have hyx : y = x := Subtype.ext (Fin.ext hname)
    subst y
    exact (accepts_own_value w hm (variableSubset w P hclosed hne x) a j (values x j)).mpr
      (h j (Finset.mem_toList.mp hj))

noncomputable def selectedLocal
    (selected : Finset (Fin (Fintype.card (Coordinate (variableWitness w hm P hclosed hne)))))
    (x : P.vars) : Finset (Fin (variableWitness w hm P hclosed hne x).dimension) := by
  classical
  exact Finset.univ.filter (fun j => coordinateEquiv (variableWitness w hm P hclosed hne) ⟨x,j⟩ ∈ selected)

noncomputable def selectedValues
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j))
    (x : P.vars) (j : Fin (variableWitness w hm P hclosed hne x).dimension) :
    ZMod ((variableWitness w hm P hclosed hne x).prime j) :=
  (variableWitness w hm P hclosed hne x).equiv
    ((flatten (variableWitness w hm P hclosed hne)).symm t x) j

noncomputable def selectedPins
    (selected : Finset (Fin (Fintype.card (Coordinate (variableWitness w hm P hclosed hne)))))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j)) : List Pin :=
  pins w hm P hclosed hne (selectedLocal w hm P hclosed hne selected)
    (selectedValues w hm P hclosed hne t)

theorem mem_selected_profile
    (selected : Finset (Fin (Fintype.card (Coordinate (variableWitness w hm P hclosed hne)))))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j))
    (x : P.vars) (a : (P.domains x.val : Set D)) :
    a.val ∈ profile w hm P (selectedPins w hm P hclosed hne selected t) x.val ↔
      CoordinatePins.MatchesAt (closedDomains w P hclosed) (variableWitness w hm P hclosed hne)
        (codeHom w P hclosed hne) selected t x a := by
  classical
  rw [profile_declared]
  simp only [selectedPins,mem_filter_pins,selectedLocal,Finset.mem_filter,Finset.mem_univ,true_and,
    CoordinatePins.MatchesAt,selectedValues]
  rfl

theorem selected_profile_eq
    (selected : Finset (Fin (Fintype.card (Coordinate (variableWitness w hm P hclosed hne)))))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j)) (x : P.vars) :
    profile w hm P (selectedPins w hm P hclosed hne selected t) x.val =
      CoordinatePins.domains (closedDomains w P hclosed) (variableWitness w hm P hclosed hne)
        (codeHom w P hclosed hne) selected t x := by
  classical
  ext a
  by_cases ha : a ∈ P.domains x.val
  · exact (mem_selected_profile w hm P hclosed hne selected t x ⟨a,ha⟩).trans
      (CoordinatePins.mem_domains_iff (closedDomains w P hclosed) (variableWitness w hm P hclosed hne)
        (codeHom w P hclosed hne) selected t x ⟨a,ha⟩).symm
  · exact iff_of_false (fun h => ha (profile_subset w hm P _ x.val h))
      (fun h => ha (CoordinatePins.domains_subset (closedDomains w P hclosed)
        (variableWitness w hm P hclosed hne) (codeHom w P hclosed hne) selected t x h))

theorem selected_profile_nonempty
    (selected : Finset (Fin (Fintype.card (Coordinate (variableWitness w hm P hclosed hne)))))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j)) (x : P.vars) :
    (profile w hm P (selectedPins w hm P hclosed hne selected t) x.val).Nonempty := by
  rw [selected_profile_eq]
  exact CoordinatePins.domains_nonempty (closedDomains w P hclosed) (variableWitness w hm P hclosed hne)
    (codeHom w P hclosed hne) selected t (codeMap_surjective w P hclosed) x

theorem selected_profile_closed (hw : IsIdempotent w)
    (selected : Finset (Fin (Fintype.card (Coordinate (variableWitness w hm P hclosed hne)))))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j)) (x : Fin n) :
    IsSubuniverse w (profile w hm P (selectedPins w hm P hclosed hne selected t) x : Set D) := by
  by_cases hx : x ∈ P.vars
  · rw [selected_profile_eq w hm P hclosed hne selected t ⟨x,hx⟩]
    exact CoordinatePins.domains_closed (closedDomains w P hclosed) (variableWitness w hm P hclosed hne)
      (codeHom w P hclosed hne) selected t hw (codeMap_surjective w P hclosed) ⟨x,hx⟩
  · rw [profile_undeclared w hm P _ x hx]
    exact hclosed x

theorem selected_profile_flatten_iff
    (selected : Finset (Fin (Fintype.card (Coordinate (variableWitness w hm P hclosed hne)))))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j))
    (a : ∀ x : P.vars,(P.domains x.val : Set D)) :
    (∀ x : P.vars,(a x).val ∈ profile w hm P (selectedPins w hm P hclosed hne selected t) x.val) ↔
      ∀ j ∈ selected,flatten (variableWitness w hm P hclosed hne) (fun x => codeMap w P hclosed x (a x)) j = t j := by
  have hlocal := forall_congr' (fun x => mem_selected_profile w hm P hclosed hne selected t x (a x))
  simpa only [codeHom] using hlocal.trans
    (CoordinatePins.matches_iff_flatten (closedDomains w P hclosed) (variableWitness w hm P hclosed hne)
      (codeHom w P hclosed hne) selected t a)

end ImpDichotomy.Complexity.SelectedCoordinatePins
