import ImpDichotomy.Algebra.ReflexiveHeapAssociativity
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The abelian group constructed from a rich relation

The operation a⊕_d b is the unique third completion of the actual
quadrilateral relation. Completion gives neutral elements and inverses;
the proved swap and associator arguments give commutativity and
associativity. This implements Zhuk1501.04597 Claim 6.7.4 with a concrete
`AddCommGroup`, using the reflexive-fullness property derived earlier in
the genuine power-cardinality branch.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {k : ℕ} {T : Set (Fin 3 → D)}

noncomputable def richHeap (hT : StronglyRich T) (e a b d : D) : D :=
  Classical.choose (quadrilateral_complete2 hT e a b d)

theorem richHeap_spec (hT : StronglyRich T) (e a b d : D) :
    quadrilateral T e a b (richHeap hT e a b d) d :=
  (Classical.choose_spec (quadrilateral_complete2 hT e a b d)).1

theorem richHeap_eq_of_mem (hT : StronglyRich T) {e a b c d : D}
    (h : quadrilateral T e a b c d) : richHeap hT e a b d = c :=
  (quadrilateral_complete2 hT e a b d).unique (richHeap_spec hT e a b d) h

theorem richHeap_right_neutral (hT : StronglyRich T) (e a d : D) :
    richHeap hT e a d d = a :=
  richHeap_eq_of_mem hT (quadrilateral_diagonal_pair hT e a d)

theorem richHeap_left_neutral (hT : StronglyRich T) (e a d : D) :
    richHeap hT e d a d = a :=
  richHeap_eq_of_mem hT (quadrilateral_cross_pair hT e d a)

theorem richHeap_commutative {w : (Fin k → D) → D}
    (hT : StronglyRich T) (hclosed : IsSubuniverse (powerOperation w) T)
    (hid : IsIdempotent w)
    (hfull : ∀ S : Set (Fin 3 → D), TotallyReflexive S →
      IsSubuniverse (powerOperation w) S → S = Set.univ) (e a b d : D) :
    richHeap hT e a b d = richHeap hT e b a d := by
  have hswap := quadrilateral_first_pair_swap hT hclosed hid hfull (richHeap_spec hT e a b d)
  exact (richHeap_eq_of_mem hT hswap).symm

theorem richHeap_map {w : (Fin k → D) → D}
    (hT : StronglyRich T) (hclosed : IsSubuniverse (powerOperation w) T)
    (hid : IsIdempotent w) (e : D) (a b d : Fin k → D) :
    w (fun i => richHeap hT e (a i) (b i) (d i)) =
      richHeap hT e (w a) (w b) (w d) := by
  have hmem := quadrilateral_closed hclosed hid e
    (fun i => ![a i, b i, richHeap hT e (a i) (b i) (d i), d i])
    (fun i => richHeap_spec hT e (a i) (b i) (d i))
  rw [powerOperation_quadruple] at hmem
  exact (richHeap_eq_of_mem hT hmem).symm

theorem richHeap_associative {w : (Fin k → D) → D}
    (hT : StronglyRich T) (hclosed : IsSubuniverse (powerOperation w) T)
    (hid : IsIdempotent w)
    (hfull : ∀ n : ℕ, ∀ S : Set (Fin n → D), 3 ≤ n → TotallyReflexive S →
      IsSubuniverse (powerOperation w) S → S = Set.univ) (e a b c d : D) :
    richHeap hT e (richHeap hT e a b d) c d =
      richHeap hT e a (richHeap hT e b c d) d := by
  exact heap_associative_of_reflexive_full (richHeap hT e)
    (richHeap_left_neutral hT e) (richHeap_right_neutral hT e)
    (richHeap_commutative hT hclosed hid (fun S hS hc => hfull 3 S (by omega) hS hc) e)
    (richHeap_map hT hclosed hid e) hfull a b c d

noncomputable def richInverse (hT : StronglyRich T) (e zero a : D) : D :=
  Classical.choose (quadrilateral_complete1 hT e a zero zero)

theorem richHeap_inverse_right (hT : StronglyRich T) (e zero a : D) :
    richHeap hT e a (richInverse hT e zero a) zero = zero :=
  richHeap_eq_of_mem hT (Classical.choose_spec (quadrilateral_complete1 hT e a zero zero)).1

/-- A concrete abelian group operation, with the chosen basepoint as zero. -/
noncomputable def richAddCommGroup {w : (Fin k → D) → D}
    (hT : StronglyRich T) (hclosed : IsSubuniverse (powerOperation w) T)
    (hid : IsIdempotent w)
    (hfull : ∀ n : ℕ, ∀ S : Set (Fin n → D), 3 ≤ n → TotallyReflexive S →
      IsSubuniverse (powerOperation w) S → S = Set.univ) (e zero : D) : AddCommGroup D := by
  letI : Add D := ⟨fun a b => richHeap hT e a b zero⟩
  letI : Zero D := ⟨zero⟩
  letI : Neg D := ⟨fun a => richInverse hT e zero a⟩
  have hcomm (a b : D) : a + b = b + a :=
    richHeap_commutative hT hclosed hid (fun S hS hc => hfull 3 S (by omega) hS hc) e a b zero
  letI : AddGroup D := AddGroup.ofLeftAxioms
    (fun a b c => richHeap_associative hT hclosed hid hfull e a b c zero)
    (fun a => richHeap_left_neutral hT e a zero)
    (fun a => by
      change richHeap hT e (richInverse hT e zero a) a zero = zero
      rw [richHeap_commutative hT hclosed hid (fun S hS hc => hfull 3 S (by omega) hS hc)]
      exact richHeap_inverse_right hT e zero a)
  exact { (inferInstance : AddGroup D) with add_comm := hcomm }

end ImpDichotomy.Algebra.OperationClone
