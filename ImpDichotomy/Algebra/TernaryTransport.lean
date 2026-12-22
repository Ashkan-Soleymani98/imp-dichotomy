import ImpDichotomy.Algebra.TaylorTransport

/-! # Carrier equivalences preserve Taylor polymorphisms of ternary tables -/

namespace ImpDichotomy

def ternaryLanguage {D : Type} (R : Finset (Fin 3 → D)) : Language D := ⟨1,fun _ => 3,fun _ => R⟩

theorem preserves_transport_ternary {D E : Type} (R : Finset (Fin 3 → D)) (S : Finset (Fin 3 → E))
    (e : D ≃ E) (hrel : ∀ a : Fin 3 → D,a∈R ↔ (e ∘ a)∈S)
    {r : ℕ} (t : (Fin r → D) → D) (ht : Preserves (ternaryLanguage R) t) :
    Preserves (ternaryLanguage S) (transportOperation e t) := by
  intro symbol rows hrows
  have hsource (i : Fin r) : (fun j : Fin 3 => e.symm (rows i j))∈R := by
    apply (hrel _).mpr
    have heq : e ∘ (fun j : Fin 3 => e.symm (rows i j))=rows i := by
      funext j
      exact e.apply_symm_apply _
    rw [heq]
    exact hrows i
  have hout := ht (0 : Fin 1) (fun i j => e.symm (rows i j)) hsource
  exact (hrel _).mp hout

theorem hasTaylor_ternary_equiv {D E : Type} (R : Finset (Fin 3 → D)) (S : Finset (Fin 3 → E))
    (e : D ≃ E) (hrel : ∀ a : Fin 3 → D,a∈R ↔ (e ∘ a)∈S) :
    HasTaylor (ternaryLanguage R) ↔ HasTaylor (ternaryLanguage S) := by
  have hback (b : Fin 3 → E) : b∈S ↔ (e.symm ∘ b)∈R := by
    simpa only [Function.comp_def,Equiv.apply_symm_apply] using (hrel (e.symm ∘ b)).symm
  constructor
  · rintro ⟨r,hr,t,ht,hTaylor⟩
    exact ⟨r,hr,transportOperation e t,preserves_transport_ternary R S e hrel t ht,
      isTaylor_transportOperation e hTaylor⟩
  · rintro ⟨r,hr,t,ht,hTaylor⟩
    exact ⟨r,hr,transportOperation e.symm t,preserves_transport_ternary S R e.symm hback t ht,
      isTaylor_transportOperation e.symm hTaylor⟩

end ImpDichotomy
