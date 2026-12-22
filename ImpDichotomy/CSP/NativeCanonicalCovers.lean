import ImpDichotomy.CSP.ScopedDomainSystems
import ImpDichotomy.CSP.ConstraintSemantics
import ImpDichotomy.CSP.NativeScopedSystems

/-! # Finite native covers of an actual canonical domain system

Unlike the crucial-cover normalization wrapper, these data impose no
normalization, criticality or compatibility requirement on the target.
They retain its literal finite variable type and actual covering proof.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Heterogeneous

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D}

structure NativeCanonicalCover (P : ScopedInstance X D) (A : ClosedDomains (X := X) w) where
  Variables : Type
  finite : Fintype Variables
  decidableEq : DecidableEq Variables
  parent : Variables → P.vars
  count : ℕ
  system : System Variables (fun y => (A.domains (parent y).val : Set D)) count
  covering : ExpandedCovering (P.domainSystem A) parent system

attribute [instance] NativeCanonicalCover.finite NativeCanonicalCover.decidableEq

end ImpDichotomy.CSP.ScopedInstance
