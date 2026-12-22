import ImpDichotomy.Complexity.LinearKernelWitnessCatalogue
import ImpDichotomy.Complexity.HeterogeneousEquationRecipes
import ImpDichotomy.Complexity.MachineLinearEquationTemplates

/-!
# The fixed literal quotient-table equation dictionary

A key records the entire local current-domain vector and the entire
quotient relation. Both are fixed finite palette data. The dictionary's
recipes are derived from the proved heterogeneous affine catalogue.
-/

namespace ImpDichotomy.Complexity.LinearEquationDictionary

open Algebra CSP Turing Computability
open LinearKernelWitnessCatalogue IndexedPrimeEquationMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m R : ℕ}

abbrev GoodTemplate (w : (Fin m → D) → D) (R : ℕ) :=
  (r : Fin (R+1)) × (S : Fin r.val → GoodSubset w) ×
    Finset (∀ i, LinearKernelCodeMachine.quotientDomain w (S i).val)

noncomputable instance (w : (Fin m → D) → D) (R : ℕ) : Fintype (GoodTemplate w R) :=
  Fintype.ofFinite _

noncomputable def code (w : (Fin m → D) → D) (T : GoodTemplate w R) :
    LinearEquationTemplateMachine.Template D R :=
  (⟨T.1,{fun i => (T.2.1 i).val}⟩,
    ⟨T.1,T.2.2.image (fun a i => (a i).val)⟩)

theorem code_injective (w : (Fin m → D) → D) : Function.Injective (code (R := R) w) := by
  classical
  rintro ⟨r,S,T⟩ ⟨s,U,V⟩ h
  have hrs : r=s := congrArg (fun x => x.1.1) h
  subst s
  have hsu : (fun i => (S i).val)=(fun i => (U i).val) := by
    apply Finset.singleton_injective
    have hh := congrArg Prod.fst h
    simpa only [code,Sigma.mk.inj_iff,heq_eq_eq,true_and] using hh
  have hSU : S=U := by
    funext i
    exact Subtype.ext (congrFun hsu i)
  subst U
  have hTV : T=V := by
    have hh := congrArg Prod.snd h
    have hh' : T.image (fun a i => (a i).val)=V.image (fun a i => (a i).val) := by
      simpa only [code,Sigma.mk.inj_iff,heq_eq_eq,true_and] using hh
    apply Finset.image_injective (f := fun a i => (a i).val) ?_ hh'
    intro a b hab
    funext i
    exact Subtype.ext (congrFun hab i)
  subst V
  rfl

noncomputable def recipes (w : (Fin m → D) → D) (hm : 2 ≤ m) (T : GoodTemplate w R) :
    List EquationRecipe :=
  encodeCatalogue (fun i => witness w hm (T.2.1 i)) (T.2.2 : Set _)

noncomputable def dictionary (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (key : LinearEquationTemplateMachine.Template D R) : List EquationRecipe := by
  classical
  exact if h : ∃ T : GoodTemplate w R, code w T=key then
    recipes w hm h.choose else [falseRecipe]

theorem dictionary_code (w : (Fin m → D) → D) (hm : 2 ≤ m) (T : GoodTemplate w R) :
    dictionary w hm (code w T)=recipes w hm T := by
  classical
  have h : ∃ U : GoodTemplate w R, code w U=code w T := ⟨T,rfl⟩
  rw [dictionary,dif_pos h]
  exact congrArg (recipes w hm) (code_injective w h.choose_spec)

theorem table_iff_equations (w : (Fin m → D) → D) (hm : 2 ≤ m) (T : GoodTemplate w R)
    (hT : IsSubuniverse (fun (args : Fin m → ∀ i, LinearKernelCodeMachine.quotientDomain w (T.2.1 i).val) i =>
      operation w (T.2.1 i) (fun q => args q i)) (T.2.2 : Set _))
    (scope : Fin T.1.val → ℕ) (row : ∀ i, LinearKernelCodeMachine.quotientDomain w (T.2.1 i).val)
    (values : ∀ p : ℕ, ℕ → ZMod p)
    (hagree : Agrees (fun i => witness w hm (T.2.1 i)) (blockWidth w hm) scope row values) :
    row ∈ T.2.2 ↔ ∀ e ∈ constraint (blockWidth w hm)
      (List.ofFn scope,dictionary w hm (code w T)), e.Holds values := by
  rw [dictionary_code]
  exact mem_iff_encoded_catalogue (fun i => witness w hm (T.2.1 i)) hm
    (fun i => (operation_isLinear w hm (T.2.1 i)).1) hT _ scope row values hagree

noncomputable def computableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (ProductMachine.encoding finEncodingBoolBool outputEncoding)
      (LinearEquationTemplateMachine.write w (dictionary (R := R) w hm) (blockWidth w hm)) :=
  LinearEquationTemplateMachine.computableInPolyTime w (dictionary w hm) (blockWidth w hm)

end ImpDichotomy.Complexity.LinearEquationDictionary
