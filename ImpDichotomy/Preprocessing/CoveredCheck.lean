import ImpDichotomy.Preprocessing.TaylorCheck

/-!
# Finite Taylor-cover preprocessing

Induced language tables and subset enumeration are computed directly from
the given finite carrier. A function is covered exactly when the checker
finds a nonempty Taylor subdomain containing its image.
-/

namespace ImpDichotomy.Preprocessing

variable {D : Type}

def inducedLanguage [Fintype D] [DecidableEq D] (Γ : Language D) (A : Finset D) : Language A where
  relationCount := Γ.relationCount
  arity := Γ.arity
  table r := Finset.univ.filter (fun a => (fun i => (a i).val) ∈ Γ.table r)

theorem inducedLanguage_eq [Fintype D] [DecidableEq D] (Γ : Language D) (A : Finset D) :
    inducedLanguage Γ A = Γ.induced A := by
  unfold inducedLanguage Language.induced
  congr 1
  funext r
  apply Finset.ext
  intro a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

def taylorSubdomainCheck [Fintype D] [DecidableEq D] (Γ : Language D) (A : Finset D) : Bool :=
  decide A.Nonempty && hasTaylorCheck (inducedLanguage Γ A)

theorem taylorSubdomainCheck_eq_true [Fintype D] [DecidableEq D] (Γ : Language D) (A : Finset D) :
    taylorSubdomainCheck Γ A = true ↔ IsTaylorSubdomain Γ A := by
  simp only [taylorSubdomainCheck, Bool.and_eq_true, decide_eq_true_eq, hasTaylorCheck_eq_true,
    inducedLanguage_eq, IsTaylorSubdomain]

def coveredFunctionCheck [Fintype D] [DecidableEq D] (Γ : Language D) (e : D → D) : Bool :=
  decide (∃ A : Finset D, taylorSubdomainCheck Γ A = true ∧ ∀ a : D, e a ∈ A)

theorem coveredFunctionCheck_eq_true [Fintype D] [DecidableEq D] (Γ : Language D) (e : D → D) :
    coveredFunctionCheck Γ e = true ↔
      ∃ A : Finset D, IsTaylorSubdomain Γ A ∧ ∀ a : D, e a ∈ A := by
  simp only [coveredFunctionCheck, decide_eq_true_eq, taylorSubdomainCheck_eq_true]

def coveredEndomorphismCheck [Fintype D] [DecidableEq D] (Γ : Language D)
    (e : endomorphisms Γ) : Bool := coveredFunctionCheck Γ e.val

theorem coveredEndomorphismCheck_eq_true [Fintype D] [DecidableEq D] (Γ : Language D)
    (e : endomorphisms Γ) : coveredEndomorphismCheck Γ e = true ↔ Covered Γ e :=
  coveredFunctionCheck_eq_true Γ e.val

def coveredDecider [Fintype D] [DecidableEq D] (Γ : Language D) (e : endomorphisms Γ) :
    Decidable (Covered Γ e) :=
  decidable_of_iff (coveredEndomorphismCheck Γ e = true) (coveredEndomorphismCheck_eq_true Γ e)

def endomorphismDecider [Fintype D] [DecidableEq D] (Γ : Language D) (e : D → D) :
    Decidable (IsEndomorphism Γ e) := by
  unfold IsEndomorphism
  infer_instance

def coveredFunctions [Fintype D] [DecidableEq D] (Γ : Language D) : Finset (D → D) :=
  Finset.univ.filter (fun e => @decide (IsEndomorphism Γ e) (endomorphismDecider Γ e) &&
    coveredFunctionCheck Γ e)

theorem mem_coveredFunctions [Fintype D] [DecidableEq D] (Γ : Language D) (e : D → D) :
    e ∈ coveredFunctions Γ ↔ IsEndomorphism Γ e ∧
      ∃ A : Finset D, IsTaylorSubdomain Γ A ∧ ∀ a : D, e a ∈ A := by
  simp only [coveredFunctions, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, decide_eq_true_eq, coveredFunctionCheck_eq_true]

end ImpDichotomy.Preprocessing
