import ImpDichotomy.CSP.NativeSelectedBodyRelations

/-! # Actual subdirect supports of a selected body, including unused names -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing

variable {I Z J : Type} {A : Z → Type}
    (boundary : I → Z) (C : J → Body I (fun i => A (boundary i)))

theorem selectedBody_pointwise_support
    (hb : Function.Injective boundary) (r : J)
    (D : ∀ z,Set (Carrier boundary C z)) (hne : ∀ z,(D z).Nonempty)
    (hbody : ∃ u∈(C r).system.Solutions,
      ∀ x,copyEquiv boundary C r x (u x)∈D (copyName boundary C r x))
    (hsupport : ∀ x (a : (C r).Carrier x),
      copyEquiv boundary C r x a∈D (copyName boundary C r x) →
      ∃ u∈(C r).system.Solutions,
        (∀ q,copyEquiv boundary C r q (u q)∈D (copyName boundary C r q)) ∧ u x=a) :
    ∀ z (a : Carrier boundary C z),a∈D z →
      ∃ t∈(selectedBody boundary C r).restrictedSolutions D,t z=a := by
  classical
  intro z a ha
  let base : ∀ q,Carrier boundary C q := fun q => Classical.choose (hne q)
  have hbase : ∀ q,base q∈D q := fun q => Classical.choose_spec (hne q)
  let t := updateBoundary (fun _ : Unit => z) base (fun _ => a)
  have ht : ∀ q,t q∈D q := updateBoundary_respects _ D base hbase _ (fun _ => ha)
  have htz : t z=a := updateBoundary_at (fun _ : Unit => z) (fun _ _ _ => Subsingleton.elim _ _) base _ ()
  by_cases hz : z∈Set.range (copyName boundary C r)
  · obtain ⟨x,rfl⟩ := hz
    let a' := (copyEquiv boundary C r x).symm a
    have ha' : copyEquiv boundary C r x a'∈D (copyName boundary C r x) := by
      simpa only [a',Equiv.apply_symm_apply] using ha
    obtain ⟨u,hu,hudom,hux⟩ := hsupport x a' ha'
    refine ⟨overwriteBody boundary C r t u,⟨?_,overwriteBody_respects boundary C r D t ht u hudom⟩,?_⟩
    · apply (selectedBody_solutions_iff boundary C r _).mpr
      rw [readBody_overwriteBody boundary C hb r]
      exact hu
    · unfold overwriteBody
      rw [updateBoundary_at _ (copyName_injective boundary C hb r),hux]
      exact Equiv.apply_symm_apply _ a
  · obtain ⟨u,hu,hudom⟩ := hbody
    refine ⟨overwriteBody boundary C r t u,⟨?_,overwriteBody_respects boundary C r D t ht u hudom⟩,?_⟩
    · apply (selectedBody_solutions_iff boundary C r _).mpr
      rw [readBody_overwriteBody boundary C hb r]
      exact hu
    · exact (updateBoundary_off (copyName boundary C r) t _ z hz).trans htz

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing
