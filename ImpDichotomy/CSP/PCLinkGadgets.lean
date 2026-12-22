import ImpDichotomy.CSP.PCMinimalBinarySlices
import ImpDichotomy.CSP.InternalDomainProducts

/-!
# The literal four-copy PC linkage gadget of source 8.8

An assignment stores x1,x2,x2' and four independent internal tuples.
All four actual original-relation conjuncts and x1 in the reduced block
are retained.  Its operation, preservation, and the five concrete source
assignment patterns are constructed here.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions.PCLink

open Algebra Relations

variable {D F : Type} {k : ℕ}

abbrev Assignment (D F : Type) := (Fin 3 → D) × (Fin 4 → F)

def operation (w : (Fin k → D) → D) (u : (Fin k → F) → F) :
    (Fin k → Assignment D F) → Assignment D F :=
  Algebra.productOperation (powerOperation w) (powerOperation u)

def gadget (R : D → D → F → Prop) (B : Set D) (a b : D) : Set (Assignment D F) :=
  {s | s.1 0 ∈ B ∧ R a (s.1 1) (s.2 0) ∧ R (s.1 0) (s.1 1) (s.2 1) ∧
    R (s.1 0) (s.1 2) (s.2 2) ∧ R b (s.1 2) (s.2 3)}

theorem operation_special {w : (Fin k → D) → D} {u : (Fin k → F) → F}
    (hw : IsSpecialWeakNearUnanimity w) (hu : IsSpecialWeakNearUnanimity u) :
    IsSpecialWeakNearUnanimity (operation w u) :=
  productOperation_isSpecialWeakNearUnanimity
    (powerOperation_isSpecialWeakNearUnanimity hw) (powerOperation_isSpecialWeakNearUnanimity hu)

theorem closed {w : (Fin k → D) → D} {u : (Fin k → F) → F}
    (hw : IsIdempotent w) {B : Set D} (hB : IsSubuniverse w B)
    {R : D → D → F → Prop}
    (hR : ∀ x y z, (∀ q, R (x q) (y q) (z q)) → R (w x) (w y) (u z)) (a b : D) :
    IsSubuniverse (operation w u) (gadget R B a b) := by
  intro s hs
  refine ⟨hB (fun q => (s q).1 0) (fun q => (hs q).1), ?_, ?_, ?_, ?_⟩
  · have h := hR (fun _ => a) (fun q => (s q).1 1) (fun q => (s q).2 0) (fun q => (hs q).2.1)
    rwa [hw a] at h
  · exact hR (fun q => (s q).1 0) (fun q => (s q).1 1) (fun q => (s q).2 1)
      (fun q => (hs q).2.2.1)
  · exact hR (fun q => (s q).1 0) (fun q => (s q).1 2) (fun q => (s q).2 2)
      (fun q => (hs q).2.2.2.1)
  · have h := hR (fun _ => b) (fun q => (s q).1 2) (fun q => (s q).2 3) (fun q => (hs q).2.2.2.2)
    rwa [hw b] at h

def firstPattern (a b c : D) (t ab bb : F) : Assignment D F :=
  (![a, c, b], ![t, t, ab, bb])

def lastPattern (_a b c : D) (t ab bb : F) : Assignment D F :=
  (![b, b, c], ![ab, bb, t, t])

def allA (a : D) (aa ba : F) : Assignment D F :=
  (![a, a, a], ![aa, aa, aa, ba])

def allB (b : D) (ab bb : F) : Assignment D F :=
  (![b, b, b], ![ab, bb, bb, bb])

def mixedPattern (a b : D) (aa ab bb : F) : Assignment D F :=
  (![a, a, b], ![aa, aa, ab, bb])

theorem firstPattern_mem {R : D → D → F → Prop} {B : Set D} {a b c : D}
    {t ab bb : F} (ha : a ∈ B) (ht : R a c t) (hab : R a b ab) (hbb : R b b bb) :
    firstPattern a b c t ab bb ∈ gadget R B a b :=
  ⟨ha, ht, ht, hab, hbb⟩

theorem lastPattern_mem {R : D → D → F → Prop} {B : Set D} {a b c : D}
    {t ab bb : F} (hb : b ∈ B) (ht : R b c t) (hab : R a b ab) (hbb : R b b bb) :
    lastPattern a b c t ab bb ∈ gadget R B a b :=
  ⟨hb, hab, hbb, ht, ht⟩

theorem allA_mem {R : D → D → F → Prop} {B : Set D} {a b : D}
    {aa ba : F} (ha : a ∈ B) (haa : R a a aa) (hba : R b a ba) :
    allA a aa ba ∈ gadget R B a b := ⟨ha, haa, haa, haa, hba⟩

theorem allB_mem {R : D → D → F → Prop} {B : Set D} {a b : D}
    {ab bb : F} (hb : b ∈ B) (hab : R a b ab) (hbb : R b b bb) :
    allB b ab bb ∈ gadget R B a b := ⟨hb, hab, hbb, hbb, hbb⟩

theorem mixedPattern_mem {R : D → D → F → Prop} {B : Set D} {a b : D}
    {aa ab bb : F} (ha : a ∈ B) (haa : R a a aa) (hab : R a b ab) (hbb : R b b bb) :
    mixedPattern a b aa ab bb ∈ gadget R B a b := ⟨ha, haa, haa, hab, hbb⟩

end ImpDichotomy.CSP.AlgebraicReductions.PCLink
