import Q484.QuantFull.SourceTorus
namespace Q484.QuantTheta
open Q484.Mixed Q484.FourierCut
open scoped Classical
noncomputable section
variable {F I : Type} [Field F] [Fintype I] {l : ℕ}
set_option maxHeartbeats 2200000

theorem extraTorusSeries (τ : F →+* ℂ) (y : I → Fˣ)
    (a : I → ℤ) (b : Fin l → ℤ) (L : (Fin l → ℂ) →L[ℂ] ℂ)
    (v : Fin l → Fin l → ℂ) (c : Fin l → ℂ)
    (hv : ∀ i, L (v i) = (b i : ℂ))
    (hphase : (∏ r, τ (y r : F) ^ a r) = Complex.exp (L c))
    (w : Fin l → ℂ) :
    HasSum (fun k => τ (torusJet y a (fun i => (b i : F)) k) * ∏ i, w i ^ k i)
      (Complex.exp (L (c + ∑ i, w i • v i))) := by
  rw [map_add, Complex.exp_add, ← hphase, map_sum]
  simpa only [map_smul, smul_eq_mul, hv, map_intCast, mul_comm] using
    torusJet_hasSum τ y a (fun i => (b i : F)) w

theorem extraConvolutionSeries (τ : F →+* ℂ) (y : I → Fˣ)
    (a : I → ℤ) (b : Fin l → ℤ) (L : (Fin l → ℂ) →L[ℂ] ℂ)
    (v : Fin l → Fin l → ℂ) (c : Fin l → ℂ)
    (hv : ∀ i, L (v i) = (b i : ℂ))
    (hphase : (∏ r, τ (y r : F) ^ a r) = Complex.exp (L c))
    (w : Fin l → ℂ) (p : (Fin l → ℕ) → F) (z : ℂ)
    (hz : HasSum (fun k => τ (p k) * ∏ i, w i ^ k i) z) :
    HasSum (fun k => τ (jetConvolution p (torusJet y a (fun i => (b i : F))) k) * ∏ i, w i ^ k i)
      (z * Complex.exp (L (c + ∑ i, w i • v i))) :=
  jetConvolution_hasSum τ p _ w hz (extraTorusSeries τ y a b L v c hv hphase w)

#print axioms extraConvolutionSeries
end
end Q484.QuantTheta
