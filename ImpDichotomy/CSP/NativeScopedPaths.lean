import ImpDichotomy.CSP.NativePhysicalPaths
import ImpDichotomy.CSP.ScopedLinkProjections
import ImpDichotomy.CSP.ScopedCyclePaths
import ImpDichotomy.CSP.LinkedDomainConsistency

/-!
# Actual native skeletons for the coded paths of the scoped adapter

Every physical coordinate is witnessed by an actual native argument.
Endpoint transports and actual coherent relation rows produce the exact
binary projection of each coded link, including repeated native scopes.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {A : Fin n → Finset D} {m : ℕ}

private theorem projection_mem_congr
    (c d : ScopedConstraint (Fin n) D) (heq : c = d) (domains : Domains (Fin n) D)
    (x y : c.scope) (x' y' : d.scope) (hx : x.val = x'.val) (hy : y.val = y'.val)
    (a b : D) : (a, b) ∈ c.binaryProjection domains x y ↔
      (a, b) ∈ d.binaryProjection domains x' y' := by
  cases heq
  have hx' : x = x' := Subtype.ext hx
  have hy' : y = y' := Subtype.ext hy
  subst x'
  subst y'
  rfl

def System.originalConstraintIndex (P : System (Fin n) (fun x => (A x : Set D)) m)
    (i : Fin P.toScoped.constraints.length) : Fin m :=
  ⟨i.val, by simpa only [System.toScoped, List.length_ofFn] using i.isLt⟩

theorem System.toScoped_get_constraint (P : System (Fin n) (fun x => (A x : Set D)) m)
    (i : Fin P.toScoped.constraints.length) :
    P.toScoped.constraints.get i = (P.constraint (P.originalConstraintIndex i)).toScoped := by
  simp only [System.toScoped, List.get_ofFn]
  rfl

theorem System.exists_native_path_for_coded_link
    (P : System (Fin n) (fun x => (A x : Set D)) m)
    {x y : P.toScoped.vars} (link : CSP.ConstraintLink P.toScoped.codedInstance x y) :
    ∃ path : Heterogeneous.ConstraintPath P x.val y.val,
      ∀ a : (A x.val : Set D), ∀ b : (A y.val : Set D), path.Supports a b →
        link.Supports P.toScoped.codedDomains a.val b.val := by
  classical
  rcases link with ⟨c, hc, first, last, hfirst, hlast⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  let xi := (Algorithm.finiteScopeIndex (P.toScoped.constraints.get i).scope).symm first
  let yi := (Algorithm.finiteScopeIndex (P.toScoped.constraints.get i).scope).symm last
  have hx : xi.val = x.val := congrArg Subtype.val hfirst
  have hy : yi.val = y.val := congrArg Subtype.val hlast
  rcases x with ⟨x, hxvars⟩
  rcases y with ⟨y, hyvars⟩
  dsimp only at hx hy
  subst x
  subst y
  let j := P.originalConstraintIndex i
  have hget := P.toScoped_get_constraint i
  let xn : (P.constraint j).toScoped.scope := ⟨xi.val, by rw [← hget]; exact xi.property⟩
  let yn : (P.constraint j).toScoped.scope := ⟨yi.val, by rw [← hget]; exact yi.property⟩
  obtain ⟨path, hpath⟩ := P.exists_path_for_physical_projection j xn yn
  refine ⟨path, ?_⟩
  intro a b hab
  apply (P.toScoped.codedLink_supports_iff i first last hfirst hlast a.val b.val).mpr
  have hproj := hpath a b hab
  exact (projection_mem_congr _ _ hget A xi yi xn yn rfl rfl a.val b.val).mpr hproj

theorem System.exists_native_path_for_coded_path
    (P : System (Fin n) (fun x => (A x : Set D)) m)
    {x y : P.toScoped.vars} (path : CSP.ConstraintPath P.toScoped.codedInstance x y) :
    ∃ native : Heterogeneous.ConstraintPath P x.val y.val,
      ∀ a : (A x.val : Set D), ∀ b : (A y.val : Set D), native.Supports a b →
        path.Supports P.toScoped.codedDomains a.val b.val := by
  induction path with
  | nil x =>
      refine ⟨.nil x.val, ?_⟩
      intro a b hab
      exact ⟨congrArg Subtype.val hab, a.property⟩
  | cons link rest ih =>
      obtain ⟨p, hp⟩ := P.exists_native_path_for_coded_link link
      obtain ⟨q, hq⟩ := ih
      refine ⟨p.append q, ?_⟩
      intro a b hab
      obtain ⟨c, hac, hcb⟩ := hab
      exact ⟨c.val, hp a c hac, hq c b hcb⟩

theorem System.toScoped_cycleConsistent
    (P : System (Fin n) (fun x => (A x : Set D)) m) (hcycle : P.IsPathCycleConsistent) :
    P.toScoped.IsCycleConsistent := by
  refine ⟨(P.toScoped.coded_oneConsistent_iff).mpr
    (P.toScoped_oneConsistent (System.oneConsistentOn_univ_of_pathCycle hcycle)), ?_⟩
  intro x a ha path
  obtain ⟨native, hnative⟩ := P.exists_native_path_for_coded_path path
  let a' : (A x.val : Set D) := ⟨a, ha⟩
  exact hnative a' a' (hcycle x.val a' native)

end ImpDichotomy.CSP.Heterogeneous
