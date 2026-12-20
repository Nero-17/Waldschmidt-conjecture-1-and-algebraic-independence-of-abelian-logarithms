import Q484.SignedFull.DirectPsiManyRowVector
namespace Q484.Signed.Direct
open MvPolynomial
open scoped ComplexConjugate
variable {F : Type} [Field F] (φ : F →+* ℂ) (ii : F) (hii : φ ii = Complex.I)
include hii in
theorem psiDyadic_norm {a : F} {b : ℕ}
    (h : ∃ x y : ℤ, (2:F)^b * a = (x:F)+(y:F)*ii) (ψ : F →+* ℂ) :
    ‖ψ a‖ = ‖φ a‖ := by
  obtain ⟨x,y,ha⟩ := h
  have hs : ii^2 = -1 := φ.injective (by rw [map_pow,hii,Complex.I_sq,map_neg,map_one])
  have he : ψ ii = Complex.I ∨ ψ ii = -Complex.I := by
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [← map_pow,hs,map_neg,map_one,Complex.I_sq]
  have hv (σ : F →+* ℂ) : (2:ℂ)^b * σ a = (x:ℂ) + (y:ℂ)*σ ii := by
    simpa only [map_mul,map_add,map_pow,map_ofNat,map_intCast] using congrArg σ ha
  have hn : ‖(2:ℂ)^b * ψ a‖ = ‖(2:ℂ)^b * φ a‖ := by
    rw [hv,hv,hii]
    rcases he with h|h
    · rw [h]
    · rw [h,← Complex.norm_conj ((x:ℂ)+(y:ℂ)*Complex.I)]
      simp
  rw [norm_mul,norm_mul] at hn
  exact mul_left_cancel₀ (by simp : ‖(2:ℂ)^b‖ ≠ 0) hn
include hii in
theorem psiDyadic_all {V S : Type} (p : S → MvPolynomial V F) (bits : ℕ) (G : ℝ)
    (hd : ∀ a j, ∃ x y : ℤ, (2:F)^bits * (p a).coeff j = (x:F)+(y:F)*ii)
    (ha : ∀ a j, ‖φ ((p a).coeff j)‖ ≤ Real.exp G) :
    ∀ (ψ : F →+* ℂ) a j, ‖ψ ((p a).coeff j)‖ ≤ Real.exp G := by
  intro ψ a j
  rw [psiDyadic_norm φ ii hii (hd a j) ψ]
  exact ha a j
#print axioms psiDyadic_all
end Q484.Signed.Direct
