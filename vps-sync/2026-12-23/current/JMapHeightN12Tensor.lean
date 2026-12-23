import Q484.General.PolynomialH
namespace Q484.OneEquation
open Matrix MvPolynomial Q484.General Q484.Readout Q484.Criterion
variable {ι κ F L : Type} [Fintype κ] [DecidableEq κ] [Field F] [Field L]

theorem n12_tensor_substitution (k : ℕ) (K : Matrix κ κ (MvPolynomial ι F))
    (e : κ → F) (f : MvPolynomial ι F) (a : ι → F)
    (τ : F →+* L) (Γ : ι → L)
    (hdet : (K.map (eval₂Hom τ Γ)).det = 1) (hf : eval₂Hom τ Γ f = 0)
    (σ : F →+* ℂ) (D : Matrix κ κ ℂ)
    (Φ : ((Fin k → κ) → ℂ) →L[ℂ] ℂ) (c : ℂ)
    (ha : eval₂Hom σ (σ ∘ a) f ≠ 0)
    (read : ∀ x, Φ (polynomialSample k K e σ D x) = c * eval₂Hom σ x f) :
    ∃ H : (Fin k → κ) → MvPolynomial ι F,
      (∀ w, H w = K.det ^ k * (∏ i, C (e (w i))) - f * C ((eval a f)⁻¹) *
        ∏ i, (K.adjugate *ᵥ (fun j => C (((K.map (eval a)) *ᵥ e) j))) (w i)) ∧
      (fun w => eval₂Hom τ Γ (H w)) = pureCoordinates k (τ ∘ e) ∧
      ∀ z : ι → ℂ,
        (fun w => eval₂Hom σ z (H w)) =
          polyH k (pureCoordinates k) (K.map (eval₂Hom σ z))
            (K.map (eval₂Hom σ (σ ∘ a))) (σ ∘ e)
            (eval₂Hom σ z f) (eval₂Hom σ (σ ∘ a) f) ∧
        tensorAction k (D * K.map (eval₂Hom σ z))
          (fun w => eval₂Hom σ z (H w)) ∈ LinearMap.ker Φ.toLinearMap := by
  exact ⟨polynomialH k K e f a, fun _ => rfl,
    polynomialH_true k K e f a τ Γ hdet hf, fun z =>
    ⟨polynomialH_eval k K e f a σ z, polynomialH_kernel k K e f a σ D z Φ c ha read⟩⟩
end Q484.OneEquation
