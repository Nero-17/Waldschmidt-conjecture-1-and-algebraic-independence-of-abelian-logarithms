import Mathlib
namespace Q484.Signed.Direct
open MvPolynomial

theorem psiRenameDyadic {V W F ι : Type} [Field F] (e : V ≃ W) (ii : F)
    (p : ι → MvPolynomial V F) {D bits : ℕ} {G : ℝ}
    (hdeg : ∀ a, (p a).totalDegree ≤ D)
    (hdy : ∀ a j, ∃ x y : ℤ, (2:F)^bits * (p a).coeff j = (x:F)+(y:F)*ii)
    (ha : ∀ (ψ : F →+* ℂ) a j, ‖ψ ((p a).coeff j)‖ ≤ Real.exp G) :
    (∀ a, (rename e (p a)).totalDegree ≤ D) ∧
    (∀ a j, ∃ x y : ℤ, (2:F)^bits * (rename e (p a)).coeff j = (x:F)+(y:F)*ii) ∧
    (∀ (ψ : F →+* ℂ) a j, ‖ψ ((rename e (p a)).coeff j)‖ ≤ Real.exp G) := by
  have hc (a : ι) (j : W →₀ ℕ) :
      (rename e (p a)).coeff j = (p a).coeff (Finsupp.mapDomain e.symm j) := by
    have he : (rename e.symm).comp (rename e) = AlgHom.id F (MvPolynomial V F) := by
      ext i
      simp
    rw [← coeff_rename_mapDomain e.symm e.symm.injective]
    exact congrArg (fun f : MvPolynomial V F => f.coeff (Finsupp.mapDomain e.symm j))
      (DFunLike.congr_fun he (p a))
  refine ⟨fun a => (totalDegree_rename_le _ _).trans (hdeg a), ?_, ?_⟩
  · intro a j
    rw [hc]
    exact hdy a _
  · intro ψ a j
    rw [hc]
    exact ha ψ a _

#print axioms psiRenameDyadic
end Q484.Signed.Direct
