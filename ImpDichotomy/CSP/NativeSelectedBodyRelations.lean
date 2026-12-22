import ImpDichotomy.CSP.NativeSelectedBodyThreeCopy

/-! # Actual boundary relations for a selected body and its retained background -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing

open Relations

variable {I Z J : Type} {A : Z → Type}
    (boundary : I → Z) (C : J → Body I (fun i => A (boundary i)))
    [Fintype Z] [Fintype J] [DecidableEq (Variables boundary C)]

def bodyRowRelation (r : J) (D : ∀ z,Set (Carrier boundary C z)) :
    Set (∀ i,A (boundary i)) :=
  {a | ∃ u∈(C r).system.Solutions,
    (∀ x,copyEquiv boundary C r x (u x)∈D (copyName boundary C r x)) ∧
    ∀ i,(C r).boundaryEquiv i (u ((C r).free i))=a i}

def backgroundRowRelation (r : J) {l : ℕ} (Q : System Z A l)
    (D : ∀ z,Set (Carrier boundary C z)) : Set (∀ i,A (boundary i)) :=
  {a | ∃ t∈(selectedBackground boundary C r Q).restrictedSolutions D,
    ∀ i,t (.inl (boundary i))=a i}

theorem bodyRowRelation_respects (r : J) (D : ∀ z,Set (Carrier boundary C z))
    {a : ∀ i,A (boundary i)} (ha : a∈bodyRowRelation boundary C r D) :
    ∀ i,a i∈D (.inl (boundary i)) := by
  obtain ⟨u,_,hu,heq⟩ := ha
  intro i
  have hi := hu ((C r).free i)
  unfold copyName copyEquiv at hi
  rw [copyCoordinate_free] at hi
  change (C r).boundaryEquiv i (u ((C r).free i))∈D (.inl (boundary i)) at hi
  rwa [heq i] at hi

theorem selected_threeCopy_satisfiable_of_relations
    (hb : Function.Injective boundary) (r : J) {l : ℕ} (Q : System Z A l)
    (D : ∀ z,Set (Carrier boundary C z))
    (S : Set I) [DecidablePred (fun i => i∈S)]
    (hne : (backgroundRowRelation boundary C r Q D ∩
      parallelogramExtension (bodyRowRelation boundary C r D) S).Nonempty) :
    ((NativeParallelogram.replacement (selectedBody boundary C r)
        (selectedBackground boundary C r Q) (selectedFree boundary C r)
        (sharedCorners boundary C r S)).restrictedSolutions
      (fun z => D (NativeParallelogram.parent (selectedFree boundary C r) z))).Nonempty := by
  classical
  obtain ⟨a,⟨t,ht,hta⟩,b,hab,hba,hb'⟩ := hne
  have hcorner : ∀ k : Fin 3,boundaryCorner boundary S a b k∈bodyRowRelation boundary C r D := by
    intro k
    fin_cases k
    · exact hab
    · exact hba
    · exact hb'
  choose rows hsol hdom hfree using hcorner
  apply selected_threeCopy_satisfiable boundary C hb r Q D S t ht b
    (bodyRowRelation_respects boundary C r D hb') rows hsol hdom
  intro k i
  rw [hfree k i]
  have heq : (fun i => t (.inl (boundary i)))=a := funext hta
  rw [heq]

theorem selected_boundary_disjoint_of_threeCopy_unsat
    (hb : Function.Injective boundary) (r : J) {l : ℕ} (Q : System Z A l)
    (D : ∀ z,Set (Carrier boundary C z))
    (S : Set I) [DecidablePred (fun i => i∈S)]
    (hunsat : (NativeParallelogram.replacement (selectedBody boundary C r)
        (selectedBackground boundary C r Q) (selectedFree boundary C r)
        (sharedCorners boundary C r S)).restrictedSolutions
      (fun z => D (NativeParallelogram.parent (selectedFree boundary C r) z))=∅) :
    Disjoint (backgroundRowRelation boundary C r Q D)
      (parallelogramExtension (bodyRowRelation boundary C r D) S) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨t,ht⟩ := selected_threeCopy_satisfiable_of_relations boundary C hb r Q D S ⟨a,ha⟩
  rw [hunsat] at ht
  exact ht

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing
