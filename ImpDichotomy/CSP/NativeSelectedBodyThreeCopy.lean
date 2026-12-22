import ImpDichotomy.CSP.NativeSelectedBodyCorners
import ImpDichotomy.CSP.NativeParallelogramDomains

/-!
# Literal three-copy solutions from three selected-body witnesses

The existential variables of the background and of every unselected body
retain their actual values and domains. Only the selected body's internal
names are copied. No closure, subdirectness, or induction premise is used.
-/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing

open Relations

variable {I Z J : Type} {A : Z → Type}
    (boundary : I → Z) (C : J → Body I (fun i => A (boundary i)))
    [Fintype Z] [Fintype J] [DecidableEq (Variables boundary C)]

theorem selected_threeCopy_satisfiable
    (hb : Function.Injective boundary) (r : J) {l : ℕ} (Q : System Z A l)
    (D : ∀ z, Set (Carrier boundary C z))
    (S : Set I) [DecidablePred (fun i => i∈S)]
    (t : ∀ z,Carrier boundary C z)
    (ht : t∈(selectedBackground boundary C r Q).restrictedSolutions D)
    (b : ∀ i,A (boundary i)) (hbD : ∀ i,b i∈D (.inl (boundary i)))
    (rows : Fin 3 → ∀ x,(C r).Carrier x)
    (hsol : ∀ k,rows k∈(C r).system.Solutions)
    (hdom : ∀ k x,copyEquiv boundary C r x (rows k x)∈D (copyName boundary C r x))
    (hfree : ∀ k i,(C r).boundaryEquiv i (rows k ((C r).free i))=
      boundaryCorner boundary S (fun i => t (.inl (boundary i))) b k i) :
    ((NativeParallelogram.replacement (selectedBody boundary C r)
        (selectedBackground boundary C r Q) (selectedFree boundary C r)
        (sharedCorners boundary C r S)).restrictedSolutions
      (fun z => D (NativeParallelogram.parent (selectedFree boundary C r) z))).Nonempty := by
  classical
  let free := selectedFree boundary C r
  let a : ∀ z : free,D z.val := fun z => ⟨t z.val,ht.2 z.val⟩
  have hbvalues : ∀ z : free,secondaryFreeValues boundary C r t b z∈D z.val := by
    apply updateBoundary_respects (sharedFreeName boundary C r) (fun z : free => D z.val)
      (primaryFreeValues boundary C r t)
    · exact fun z => ht.2 z.val
    · exact hbD
  let b' : ∀ z : free,D z.val := fun z => ⟨secondaryFreeValues boundary C r t b z,hbvalues z⟩
  have ha : a∈LinearTags.reducedBoundary (selectedBackground boundary C r Q) D free := by
    apply (NativeParallelogram.reducedBoundary_iff _ _ _ _).mpr
    exact ⟨t,ht,fun _ => rfl⟩
  have hcorner (k : Fin 3) :
      NativeParallelogram.corner (A := fun z => D z) free
        (sharedCorners boundary C r S) a b' k∈
      LinearTags.reducedBoundary (selectedBody boundary C r) D free := by
    apply (NativeParallelogram.reducedBoundary_iff _ _ _ _).mpr
    refine ⟨overwriteBody boundary C r t (rows k),⟨?_,?_⟩,?_⟩
    · apply (selectedBody_solutions_iff boundary C r _).mpr
      rw [readBody_overwriteBody boundary C hb r]
      exact hsol k
    · exact overwriteBody_respects boundary C r D t ht.2 (rows k) (hdom k)
    · intro z
      have hc := congrFun (NativeParallelogram.corner_values D free
        (sharedCorners boundary C r S) a b' k) z
      exact (overwriteBody_free_corner boundary C hb r S t b rows hfree k z).trans hc.symm
  apply (NativeParallelogram.restricted_satisfiable_iff _ _ D free
    (selectedBackground_scopes_free boundary C r Q) (sharedCorners boundary C r S)).mpr
  exact ⟨a,ha,b',hcorner 0,hcorner 1,hcorner 2⟩

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing
