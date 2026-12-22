import ImpDichotomy.CSP.InternalDomainProducts

/-! # Actual binary products with a common absorber term or centers -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} {k : ℕ} {w : (Fin k → D) → D} {v : (Fin k → E) → E}

theorem absorbsWith_pair {B : Set D} {C : Set E} (term : AlgebraTerm k (Fin 2))
    (htB : AbsorbsWith w Set.univ B term) (htC : AbsorbsWith v Set.univ C term) :
    AbsorbsWith (Algebra.productOperation w v) Set.univ (B ×ˢ C) term := by
  intro a _ q hq
  rw [Algebra.eval_productOperation]
  exact ⟨htB (fun p => (a p).1) (fun _ => Set.mem_univ _) q (fun p hp => (hq p hp).1),
    htC (fun p => (a p).2) (fun _ => Set.mem_univ _) q (fun p hp => (hq p hp).2)⟩

theorem binaryAbsorbs_pair_with_term {B : Set D} {C : Set E}
    (hB : IsSubuniverse w B) (hC : IsSubuniverse v C)
    (term : AlgebraTerm k (Fin 2))
    (htB : AbsorbsWith w Set.univ B term) (htC : AbsorbsWith v Set.univ C term) :
    BinaryAbsorbs (Algebra.productOperation w v) Set.univ (B ×ˢ C) :=
  ⟨Set.subset_univ _, isSubuniverse_univ _, hB.prod hC, term, absorbsWith_pair term htB htC⟩

theorem IsCenter.pair_of_nonempty {B : Set D} {C : Set E}
    (hB : IsCenter w B) (hC : IsCenter v C) (hBne : B.Nonempty) (hCne : C.Nonempty) :
    IsCenter (Algebra.productOperation w v) (B ×ˢ C) := by
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨c, hc⟩ := hCne
  have hw := productOperation_isSpecialWeakNearUnanimity hB.1 hC.1
  let fstHom : OperationHom (Algebra.productOperation w v) w := ⟨Prod.fst, fun _ => rfl⟩
  let sndHom : OperationHom (Algebra.productOperation w v) v := ⟨Prod.snd, fun _ => rfl⟩
  have hfst : Function.Surjective fstHom := fun d => ⟨(d, c), rfl⟩
  have hsnd : Function.Surjective sndHom := fun e => ⟨(b, e), rfl⟩
  exact (hB.preimage fstHom hfst hw).inter_of_nonempty
    (hC.preimage sndHom hsnd hw) ⟨(b, c), hb, hc⟩

end ImpDichotomy.CSP.AlgebraicReductions
