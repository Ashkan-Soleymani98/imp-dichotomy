import ImpDichotomy.CSP.NativeEmbeddedConstraints

/-!
# Actual finite native systems sharing only displayed free coordinates

A body coordinate has its actual carrier, and each designated free
coordinate has an actual equivalence with the corresponding background
carrier. All internal names are fresh tagged pairs. This is concrete data
for pp conjunctions, not an existence or solution-preservation principle.
-/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing

variable {I Z J : Type} {A : Z → Type}

structure Body (I : Type) (B : I → Type) where
  Variables : Type
  finite : Fintype Variables
  Carrier : Variables → Type
  count : ℕ
  system : System Variables Carrier count
  free : I → Variables
  free_injective : Function.Injective free
  boundaryEquiv : ∀ i,Carrier (free i)≃B i

attribute [instance] Body.finite

variable (boundary : I → Z) (C : J → Body I (fun i => A (boundary i)))

abbrev Internal (j : J) := {x : (C j).Variables // x∉Set.range (C j).free}
abbrev Variables := Z ⊕ (Σ j : J,Internal boundary C j)

def Carrier : Variables boundary C → Type
  | .inl z => A z
  | .inr ⟨j,x⟩ => (C j).Carrier x.val

noncomputable def copyCoordinate (j : J) (x : (C j).Variables) :
    Σ z : Variables boundary C,(C j).Carrier x≃Carrier boundary C z := by
  classical
  exact if hx : ∃ i,(C j).free i=x then
    ⟨.inl (boundary (Classical.choose hx)),
      (Equiv.cast (congrArg (C j).Carrier (Classical.choose_spec hx).symm)).trans
        ((C j).boundaryEquiv (Classical.choose hx))⟩
    else ⟨.inr ⟨j,⟨x,hx⟩⟩,Equiv.refl _⟩

noncomputable def copyName (j : J) (x : (C j).Variables) : Variables boundary C :=
  (copyCoordinate boundary C j x).1

noncomputable def copyEquiv (j : J) (x : (C j).Variables) :
    (C j).Carrier x≃Carrier boundary C (copyName boundary C j x) :=
  (copyCoordinate boundary C j x).2

@[simp] theorem copyName_free (j : J) (i : I) :
    copyName boundary C j ((C j).free i)=.inl (boundary i) := by
  classical
  have hx : ∃ q,(C j).free q=(C j).free i := ⟨i,rfl⟩
  rw [copyName,copyCoordinate,dif_pos hx]
  exact congrArg (fun q => (Sum.inl (boundary q) : Variables boundary C))
    ((C j).free_injective (Classical.choose_spec hx))

theorem copyName_injective (hb : Function.Injective boundary) (j : J) :
    Function.Injective (copyName boundary C j) := by
  classical
  intro x y hxy
  by_cases hx : ∃ i,(C j).free i=x
  · by_cases hy : ∃ i,(C j).free i=y
    · simp only [copyName,copyCoordinate,dif_pos hx,dif_pos hy] at hxy
      have hchoose : Classical.choose hx=Classical.choose hy := hb (Sum.inl.inj hxy)
      exact (Classical.choose_spec hx).symm.trans
        ((congrArg (C j).free hchoose).trans (Classical.choose_spec hy))
    · simp only [copyName,copyCoordinate,dif_pos hx,dif_neg hy] at hxy
      cases hxy
  · by_cases hy : ∃ i,(C j).free i=y
    · simp only [copyName,copyCoordinate,dif_neg hx,dif_pos hy] at hxy
      cases hxy
    · simp only [copyName,copyCoordinate,dif_neg hx,dif_neg hy] at hxy
      have hsub : (⟨x,hx⟩ : Internal boundary C j)=⟨y,hy⟩ := by
        simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using Sum.inr.inj hxy
      exact congrArg Subtype.val hsub

noncomputable def bodyConstraints (j : J) : List (Constraint (Variables boundary C) (Carrier boundary C)) :=
  List.ofFn (fun q => ((C j).system.constraint q).mapVariables
    (copyName boundary C j) (copyEquiv boundary C j))

def backgroundConstraints {l : ℕ} (Q : System Z A l) :
    List (Constraint (Variables boundary C) (Carrier boundary C)) :=
  List.ofFn (fun q => (Q.constraint q).mapVariables Sum.inl (fun _ => Equiv.refl _))

noncomputable def readBody (j : J) (t : ∀ z,Carrier boundary C z) : ∀ x,(C j).Carrier x :=
  fun x => (copyEquiv boundary C j x).symm (t (copyName boundary C j x))

def readBackground (t : ∀ z,Carrier boundary C z) : ∀ z,A z := fun z => t (.inl z)

theorem bodyConstraints_satisfied_iff (j : J) (t : ∀ z,Carrier boundary C z) :
    (∀ c∈bodyConstraints boundary C j,c.Satisfies t) ↔ readBody boundary C j t∈(C j).system.Solutions := by
  constructor
  · intro h q
    exact h _ (List.mem_ofFn.mpr ⟨q,rfl⟩)
  · intro h c hc
    obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hc
    exact h q

theorem backgroundConstraints_satisfied_iff {l : ℕ} (Q : System Z A l) (t : ∀ z,Carrier boundary C z) :
    (∀ c∈backgroundConstraints boundary C Q,c.Satisfies t) ↔ readBackground boundary C t∈Q.Solutions := by
  constructor
  · intro h q
    exact h _ (List.mem_ofFn.mpr ⟨q,rfl⟩)
  · intro h c hc
    obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hc
    exact h q

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing
