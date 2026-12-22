import ImpDichotomy.CSP.PCBinaryFactors

/-! # An onto map to a PC algebra cannot have both product slices full

Fixing the first input gives an actual onto homomorphism from the second
factor. The resulting ternary relation has one arbitrary obstruction-free
factor and two PC factors. Its three binary projections are full, so the
proved binary decomposition makes it full, contradicting equality of its
last two coordinates at the fixed first input.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions.PCProductMaps

open Algebra Relations

variable {A B K : Type} {r : ℕ}

def fixedLeftHom {u : (Fin r → A) → A} {v : (Fin r → B) → B} {w : (Fin r → K) → K}
    (f : OperationHom (Algebra.productOperation u v) w) (hu : IsIdempotent u) (a : A) :
    OperationHom v w where
  toFun b := f (a,b)
  map_operation := by
    intro args
    simpa only [Algebra.productOperation,hu a] using f.map_operation (fun i => (a,args i))

def Carrier (A K : Type) : Fin 3 → Type := Fin.cases A (fun _ => K)

def operation (u : (Fin r → A) → A) (w : (Fin r → K) → K) :
    (i : Fin 3) → (Fin r → Carrier A K i) → Carrier A K i :=
  Fin.cases u (fun _ => w)

def row (a : A) (k l : K) : ∀ i, Carrier A K i := Fin.cases a (Fin.cases k (fun _ => l))

theorem false_of_full_product_hom_slices [Fintype A] [Fintype K] [Nontrivial K] [Nonempty A]
    {u : (Fin r → A) → A} {v : (Fin r → B) → B} {w : (Fin r → K) → K}
    (hu : IsSpecialWeakNearUnanimity u) (hw : IsSpecialWeakNearUnanimity w)
    (hnoA : NoProperBinaryAbsorber u) (hncA : NoProperCenter u)
    (hpc : PolynomiallyComplete w) (hnoK : NoProperBinaryAbsorber w) (hncK : NoProperCenter w)
    (f : OperationHom (Algebra.productOperation u v) w)
    (hA : ∀ a : A, ∀ k : K, ∃ b, f (a,b) = k)
    (hB : ∀ b : B, ∀ k : K, ∃ a, f (a,b) = k) : False := by
  classical
  let a₀ : A := Classical.arbitrary A
  let g := fixedLeftHom f hu.1.1 a₀
  have hg : Function.Surjective g := fun k => hA a₀ k
  let ops := operation u w
  let T : Set (∀ i, Carrier A K i) :=
    {t | ∃ b : B, t 1 = f (t 0,b) ∧ t 2 = g b}
  have hT : IsSubuniverse (Relations.productOperation ops) T := by
    intro t ht
    choose b h1 h2 using ht
    refine ⟨v b,?_,?_⟩
    · change w (fun i => t i 1) = f (Algebra.productOperation u v (fun i => (t i 0,b i)))
      rw [f.map_operation]
      exact congrArg w (funext h1)
    · change w (fun i => t i 2) = g (v b)
      rw [g.map_operation]
      exact congrArg w (funext h2)
  have hrow (a : A) (b : B) : row a (f (a,b)) (g b) ∈ T := ⟨b,rfl,rfl⟩
  letI : ∀ i : Fin 3, Fintype (Carrier A K i) :=
    Fin.cases (motive := fun i => Fintype (Carrier A K i))
      (by change Fintype A; infer_instance)
      (fun i => by change Fintype K; infer_instance)
  have hops : ∀ i, IsSpecialWeakNearUnanimity (ops i) := by
    intro i
    fin_cases i
    · exact hu
    · exact hw
    · exact hw
  have hno : ∀ i, NoProperBinaryAbsorber (ops i) := by
    intro i
    fin_cases i
    · exact hnoA
    · exact hnoK
    · exact hnoK
  have hnc : ∀ i, NoProperCenter (ops i) := by
    intro i
    fin_cases i
    · exact hncA
    · exact hncK
    · exact hncK
  have hPC : ∀ i, i ≠ (0 : Fin 3) → PolynomiallyComplete (ops i) := by
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact hpc
    · exact hpc
  obtain ⟨k,l,hkl⟩ := exists_pair_ne K
  obtain ⟨b₀,hb₀⟩ := hA a₀ k
  have hTne : T.Nonempty := ⟨row a₀ (f (a₀,b₀)) (g b₀),hrow a₀ b₀⟩
  have hsub : IsSubdirectRelation T := by
    intro i a
    fin_cases i
    · exact ⟨row a (f (a,b₀)) (g b₀),hrow a b₀,rfl⟩
    · obtain ⟨b,hb⟩ := hA a₀ a
      exact ⟨row a₀ (f (a₀,b)) (g b),hrow a₀ b,hb⟩
    · obtain ⟨b,hb⟩ := hg a
      exact ⟨row a₀ (f (a₀,b)) (g b),hrow a₀ b,hb⟩
  obtain ⟨b₁,hb₁⟩ := hA a₀ k
  obtain ⟨b₂,hb₂⟩ := hg l
  obtain ⟨a₁₂,ha₁₂⟩ := hB b₂ k
  have h01 : row a₀ k (g b₁) ∈ T := ⟨b₁,hb₁.symm,rfl⟩
  have h02 : row a₀ (f (a₀,b₂)) l ∈ T := ⟨b₂,rfl,hb₂.symm⟩
  have h12 : row a₁₂ k l ∈ T := ⟨b₂,ha₁₂.symm,hb₂.symm⟩
  have hbad : row a₀ k l ∈ T := by
    apply pc_subdirect_binary_decomposable_except ops hops hno hnc 0 hPC hT hTne hsub
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨row a₀ k (g b₁),h01,rfl,rfl⟩
    · exact ⟨row a₀ k (g b₁),h01,rfl,rfl⟩
    · exact ⟨row a₀ (f (a₀,b₂)) l,h02,rfl,rfl⟩
    · exact ⟨row a₀ k (g b₁),h01,rfl,rfl⟩
    · exact ⟨row a₀ k (g b₁),h01,rfl,rfl⟩
    · exact ⟨row a₁₂ k l,h12,rfl,rfl⟩
    · exact ⟨row a₀ (f (a₀,b₂)) l,h02,rfl,rfl⟩
    · exact ⟨row a₁₂ k l,h12,rfl,rfl⟩
    · exact ⟨row a₀ (f (a₀,b₂)) l,h02,rfl,rfl⟩
  obtain ⟨b,hk,hl⟩ := hbad
  exact hkl (hk.trans hl.symm)

end ImpDichotomy.CSP.AlgebraicReductions.PCProductMaps
