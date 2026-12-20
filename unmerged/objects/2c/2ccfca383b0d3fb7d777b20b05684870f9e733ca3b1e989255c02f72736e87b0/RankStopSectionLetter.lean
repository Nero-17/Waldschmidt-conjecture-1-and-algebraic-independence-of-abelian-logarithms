import Q484.HeightFull.ChosenManyPsiRename
import Q484.HeightFull.ChosenManyPsiReindex

namespace Q484.Height
open Q484.Signed.Direct MarkedProjection MvPolynomial

theorem rankStopSectionLetter {I S K F : Type} [Field K] [Field F] [Algebra K F]
    (labels : I ⊕ (Bool × Fin 2) → Type) (τ : F →+* ℂ) (imag : K)
    (hi : τ (algebraMap K F imag) = Complex.I)
    (q : S → MvPolynomial (Unit × P labels) K) {D bits : ℕ} {G : ℝ}
    (hdeg : ∀ u, (q u).totalDegree ≤ D)
    (hdy : ∀ u j, ∃ x y : ℤ, (2:K)^bits * (q u).coeff j = (x:K)+(y:K)*imag)
    (ha : ∀ (ψ : K →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp G) :
    let ii := algebraMap K F imag
    let letter := fun u => rename (psiPReindex labels) (MvPolynomial.map (algebraMap K F) (q u))
    τ ii = Complex.I ∧ (∀ u, (letter u).totalDegree ≤ D) ∧
    (∀ u j, ∃ x y : ℤ, (2:F)^bits * (letter u).coeff j = (x:F)+(y:F)*ii) ∧
    ∀ (ψ : F →+* ℂ) u j, ‖ψ ((letter u).coeff j)‖ ≤ Real.exp G := by
  intro ii letter
  refine ⟨hi, psiRenameDyadic (psiPReindex labels) ii
    (fun u => MvPolynomial.map (algebraMap K F) (q u)) ?_ ?_ ?_⟩
  · intro u
    simpa only [totalDegree, support_map_of_injective _ (algebraMap K F).injective] using hdeg u
  · intro u j
    obtain ⟨x,y,h⟩ := hdy u j
    refine ⟨x,y,?_⟩
    rw [coeff_map]
    simpa only [map_mul,map_pow,map_ofNat,map_add,map_intCast] using
      congrArg (algebraMap K F) h
  · intro ψ u j
    rw [coeff_map]
    exact ha (ψ.comp (algebraMap K F)) u j
#print axioms rankStopSectionLetter
end Q484.Height

