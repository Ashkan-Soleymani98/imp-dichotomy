import ImpDichotomy.Complexity.FiniteFieldWitnessCorrectness
import ImpDichotomy.CSP.AffineLearning

/-! # Transporting learned parameter equations to ambient coordinates

A linearly independent direction family makes the dual row system solvable.
The transported target includes both the parameter anchor and the current
particular point. No arbitrary linear functional or inverse matrix is
assumed as an input.
-/

namespace ImpDichotomy.Complexity.AffineEquationTransport

open scoped BigOperators
open CSP.FiniteFieldColumnElimination

variable {F : Type} [Field F] {n k : ℕ}

def dot (a x : Fin n → F) : F := ∑ j,a j*x j

def dotMap (a : Fin n → F) : (Fin n → F) →ₗ[F] F where
  toFun := dot a
  map_add' x y := by simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' s x := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [RingHom.id_apply]
    ring

def parameterize (point : Fin n → F) (basis : Fin k → Fin n → F) (z : Fin k → F) : Fin n → F :=
  point+∑ i,z i • basis i

theorem dot_parameterize (a point : Fin n → F) (basis : Fin k → Fin n → F) (z : Fin k → F) :
    dot a (parameterize point basis z)=dot a point+∑ i,z i*dot a (basis i) := by
  change dotMap a (point+∑ i,z i • basis i)=_
  simp only [map_add,map_sum,map_smul,smul_eq_mul,dotMap]
  rfl

theorem exists_dual_coefficients (basis : Fin k → Fin n → F) (hlin : LinearIndependent F basis) (c : Fin k → F) :
    ∃ a : Fin n → F,∀ i,dot a (basis i)=c i := by
  classical
  let f:=Finsupp.linearCombination F basis
  obtain ⟨g,hg⟩:=f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hlin.finsuppLinearCombination_injective)
  let L : (Fin n → F) →ₗ[F] F:=(Finsupp.linearCombination F c).comp g
  have hL (i : Fin k) : L (basis i)=c i := by
    have hgi:=LinearMap.congr_fun hg (Finsupp.single i (1 : F))
    have hgv : g (basis i)=Finsupp.single i (1 : F) := by
      simpa only [LinearMap.comp_apply,LinearMap.id_apply,f,Finsupp.linearCombination_single,one_smul] using hgi
    simp only [L,LinearMap.comp_apply,hgv,Finsupp.linearCombination_single,one_smul]
  let a : Fin n → F:=fun j => L (Pi.single j 1)
  have hdot (x : Fin n → F) : dot a x=L x := by
    have hx : x=∑ j : Fin n,x j • (Pi.single j (1 : F) : Fin n → F) := by
      funext j
      simp [Pi.single_apply]
    conv_rhs => rw [hx]
    simp only [map_sum,map_smul,smul_eq_mul,dot,a]
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_comm _ _
  exact ⟨a,fun i => (hdot (basis i)).trans (hL i)⟩

def dualRows (basis : Fin k → Fin n → F) (c : Fin k → F) : List (Equation F n) :=
  List.ofFn (fun i => (c i,basis i))

variable [Fintype F] [DecidableEq F]

theorem dualRows_satisfiable (basis : Fin k → Fin n → F) (hlin : LinearIndependent F basis) (c : Fin k → F) :
    Satisfiable (dualRows basis c) := by
  obtain ⟨a,ha⟩:=exists_dual_coefficients basis hlin c
  refine ⟨a,?_⟩
  intro r hr
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hr
  change dot (basis i) a=c i
  rw [show dot (basis i) a=dot a (basis i) from Finset.sum_congr rfl (fun _ _ => mul_comm _ _)]
  exact ha i

def globalTarget (point a : Fin n → F) (anchor c : Fin k → F) (target : F) : F :=
  target+dot c anchor+dot a point

def transportedRow (point a : Fin n → F) (anchor c : Fin k → F) (target : F) : Equation F n :=
  (globalTarget point a anchor c target,a)

theorem transportedRow_correct (point a : Fin n → F) (basis : Fin k → Fin n → F)
    (anchor c : Fin k → F) (target : F) (ha : ∀ i,dot a (basis i)=c i) (z : Fin k → F) :
    Holds (transportedRow point a anchor c target) (parameterize point basis z) ↔
      (CSP.AffineLearning.AnchoredEquation.mk anchor c target).Holds z := by
  change dot a (parameterize point basis z)=globalTarget point a anchor c target ↔ _
  rw [dot_parameterize]
  simp only [ha,globalTarget,CSP.AffineLearning.AnchoredEquation.Holds,mul_sub,Finset.sum_sub_distrib]
  have hc : (∑ i,z i*c i)=dot c z:=Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hc]
  change dot a point+dot c z=target+dot c anchor+dot a point ↔ dot c z-dot c anchor=target
  constructor <;> intro h <;> linear_combination h

end ImpDichotomy.Complexity.AffineEquationTransport
