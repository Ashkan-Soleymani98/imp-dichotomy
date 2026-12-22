import ImpDichotomy.CSP.NativeTableLanguage
import ImpDichotomy.CSP.CoordinateStability

/-!
# Coordinate stability of the actual named-table encoding

Pairs of subtype values are embedded by their underlying values. A pair
in this image supplies an actual new subtype value; hence updating the
numbered raw table is exactly the image of the original native update.
The proof uses the actual table enumeration and its explicit argument
equivalence, rather than assuming that coding preserves congruences.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Relations

variable {X D : Type} [Fintype D] {E : X → Finset D}

def subtypeValuePairs {S : Set D} (σ : Set (S × S)) : Set (D × D) :=
  (fun p : S × S => (p.1.val,p.2.val)) '' σ

theorem Constraint.valueTable_stableAt (c : Constraint X (fun x => (E x : Set D)))
    [DecidableEq c.Index] (q : Fin (Fintype.card c.Index))
    (σ : Set ((E (c.scope (c.argumentNumbers.symm q)) : Set D) ×
      (E (c.scope (c.argumentNumbers.symm q)) : Set D)))
    (hσ : StableAt c.relation (c.argumentNumbers.symm q) σ) :
    StableAt {t | t ∈ c.valueTable} q (subtypeValuePairs σ) := by
  intro t ht b htb
  obtain ⟨a,ha,rfl⟩ := (c.mem_valueTable t).mp ht
  obtain ⟨⟨u,v⟩,huv,hvalues⟩ := htb
  have hu : u=a (c.argumentNumbers.symm q) := Subtype.ext (congrArg Prod.fst hvalues)
  have hv : v.val=b := congrArg Prod.snd hvalues
  subst u
  apply (c.mem_valueTable _).mpr
  refine ⟨Function.update a (c.argumentNumbers.symm q) v, hσ a ha v huv, ?_⟩
  funext j
  by_cases hj : j=q
  · subst j
    simp only [Function.update_self]
    exact hv
  · have hij : c.argumentNumbers.symm j ≠ c.argumentNumbers.symm q := fun h => hj (c.argumentNumbers.symm.injective h)
    simp only [Function.update_of_ne hij,Function.update_of_ne hj]

end ImpDichotomy.CSP.Heterogeneous
