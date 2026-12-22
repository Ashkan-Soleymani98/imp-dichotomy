import ImpDichotomy.CSP.AllWeakerSubdirectOccurrence
import ImpDichotomy.CSP.PrimeExtensionArgumentTransport
import ImpDichotomy.CSP.NullaryPrimeExtensions
import ImpDichotomy.CSP.LinkedConnectedSelections

/-! # Prime extensions of original constraints from actual connected covers

Simultaneous weakening subdirectness forces an unchanged original
relation in the literal nonsubdirect connected cover. Its linked paths
construct the prime extension, which is then transported to the exact
original arguments. False nullary relations are included.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X Y : Type} {A : X→Type} {m l k : ℕ}
    [∀ x,Finite (A x)] [∀ x,Nonempty (A x)]
    {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
    {w : ∀ x,(Fin k→A x)→A x}

theorem ExpandedCovering.exists_original_prime_extension
    {parent : Y→X} {Q : System Y (fun y => A (parent y)) l}
    [∀ j,DecidableEq (Q.constraint j).Index]
    (hcover : ExpandedCovering P parent Q) (F : ForkData Q (fun y => w (parent y)))
    (hcycle : Q.IsPathCycleConsistent) (hconnected : F.IsConnected) (hlinked : Q.IsLinked)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hno : ∀ j,NoDummy (P.constraint j).relation)
    (hsub : IsSubdirectRelation (P.solutionsAfterAllWeakenings w))
    (hnot : ¬IsSubdirectRelation Q.Solutions)
    (hw : ∀ x,IsSpecialWeakNearUnanimity (w x)) (hk : 3≤k) :
    ∃ selected : Fin m,∃ p : ℕ,p.Prime ∧
      IsIdempotent (sumOperation (G := ZMod p) (k := k)) ∧
      ∃ ζ : Set ((∀ i,A ((P.constraint selected).scope i))×ZMod p),
        CompatibleRelation (Relations.productOperation (fun i => w ((P.constraint selected).scope i)))
          (sumOperation (G := ZMod p) (k := k)) ζ ∧
        (P.constraint selected).relation⊂Prod.fst '' ζ ∧
        ∀ a,(a,0)∈ζ ↔ a∈(P.constraint selected).relation := by
  obtain ⟨j,selected,⟨E⟩⟩ := hcover.exists_original_relation_of_not_subdirect
    (fun q => (F.critical q).meet_irreducible.closed) hinj hno hsub hnot
  obtain ⟨p,hp,hid,ζ,hζ,hstrict,hzero⟩ :=
    F.exists_prime_constraint_extension_of_linked_including_nullary hcycle hconnected hlinked j
      (fun y => hw (parent y)) hk
  exact ⟨selected,p,hp,hid,E.exists_prime_extension _ _ w p ⟨ζ,hζ,hstrict,hzero⟩⟩

theorem ExpandedCovering.exists_original_prime_extension_of_selection
    {parent : Y→X} {Q : System Y (fun y => A (parent y)) l}
    [∀ j,DecidableEq (Q.constraint j).Index]
    (hcover : ExpandedCovering P parent Q) (hcycle : Q.IsPathCycleConsistent)
    (selection : NonSubdirectLinkedConnectedSelection Q (fun y => w (parent y)))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hno : ∀ j,NoDummy (P.constraint j).relation)
    (hsub : IsSubdirectRelation (P.solutionsAfterAllWeakenings w))
    (hw : ∀ x,IsSpecialWeakNearUnanimity (w x)) (hk : 3≤k) :
    ∃ selected : Fin m,∃ p : ℕ,p.Prime ∧
      IsIdempotent (sumOperation (G := ZMod p) (k := k)) ∧
      ∃ ζ : Set ((∀ i,A ((P.constraint selected).scope i))×ZMod p),
        CompatibleRelation (Relations.productOperation (fun i => w ((P.constraint selected).scope i)))
          (sumOperation (G := ZMod p) (k := k)) ζ ∧
        (P.constraint selected).relation⊂Prod.fst '' ζ ∧
        ∀ a,(a,0)∈ζ ↔ a∈(P.constraint selected).relation := by
  have hselected : ExpandedCovering P parent (Q.selectConstraints selection.indices) :=
    ⟨fun j => hcover.constraint (selection.indices j)⟩
  exact hselected.exists_original_prime_extension selection.forks
    (Q.selectConstraints_cycle selection.indices hcycle) selection.connected selection.linked
    hinj hno hsub selection.not_subdirect hw hk

end ImpDichotomy.CSP.Heterogeneous
