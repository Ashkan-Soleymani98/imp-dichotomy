import ImpDichotomy.Algebra.PairedTuples

/-!
# The four-coordinate ternary-chain square

The actual auxiliary relation B′ in Pinsker math/0211420, Lemma 2.1.45.
Its four ternary conjuncts force complementary coordinate identifications.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type}

def ternaryChainSquare (R : Set (Fin 3 → D)) : Set (Fin 4 → D) :=
  {a | ∃ b c : D, ![a 0, a 1, b] ∈ R ∧ ![b, a 2, a 3] ∈ R ∧
    ![a 1, a 0, c] ∈ R ∧ ![c, a 2, a 3] ∈ R}

theorem Invariant.ternaryChainSquare {C : OperationClone D} {R : Set (Fin 3 → D)}
    (hR : C.Invariant R) : C.Invariant (ternaryChainSquare R) := by
  classical
  intro n f hf a ha
  choose b c h1 h2 h3 h4 using ha
  refine ⟨f b, f c, ?_, ?_, ?_, ?_⟩
  · convert hR n f hf (fun i => ![a i 0, a i 1, b i]) h1 using 1
    funext q
    fin_cases q <;> rfl
  · convert hR n f hf (fun i => ![b i, a i 2, a i 3]) h2 using 1
    funext q
    fin_cases q <;> rfl
  · convert hR n f hf (fun i => ![a i 1, a i 0, c i]) h3 using 1
    funext q
    fin_cases q <;> rfl
  · convert hR n f hf (fun i => ![c i, a i 2, a i 3]) h4 using 1
    funext q
    fin_cases q <;> rfl

theorem pairedTuples_subset_ternaryChainSquare {R : Set (Fin 3 → D)}
    (h01 : ∀ a : Fin 3 → D, a 0 = a 1 → a ∈ R)
    (h02 : ∀ a : Fin 3 → D, a 0 = a 2 → a ∈ R) :
    pairedTuples D ⊆ ternaryChainSquare R := by
  intro a ha
  rcases pairedTuples_cases ha with h | h | h
  · refine ⟨a 2, a 2, h01 _ h.1, h01 _ rfl, h01 _ h.1.symm, h01 _ rfl⟩
  · refine ⟨a 0, a 1, h02 _ rfl, h01 _ h.1, h02 _ rfl, h02 _ h.2⟩
  · refine ⟨a 0, a 1, h02 _ rfl, h02 _ h.1, h02 _ rfl, h01 _ h.2⟩

theorem ternaryChainSquare_pair23_forces01 {R : Set (Fin 3 → D)}
    (hsmall12 : ∀ a ∈ R, a 1 = a 2 → ∀ p q : Fin 3, a p = a q)
    (hantiswap : ∀ a b c : D, ![a, b, c] ∈ R → ![b, a, c] ∈ R → a = b)
    {a : Fin 4 → D} (ha : a ∈ ternaryChainSquare R) (h23 : a 2 = a 3) : a 0 = a 1 := by
  obtain ⟨b, c, h1, h2, h3, h4⟩ := ha
  have hb : b = a 2 := (hsmall12 _ h2 h23) 0 1
  have hc : c = a 2 := (hsmall12 _ h4 h23) 0 1
  apply hantiswap (a 0) (a 1) (a 2)
  · simpa only [hb] using h1
  · simpa only [hc] using h3

end ImpDichotomy.Algebra.OperationClone
