import Q484.CrystalFull.JetManyFramesForty

namespace Q484.CrystalFull

theorem jetTransport_final_forty {I F K : Type*} [Field F] [NormedField K]
    (φ : F →+* K) (f : MvPolynomial I F) (u : F)
    {ρ p W L P M : ℝ} {D E J H : ℕ}
    (hr : 0 < ρ) (hp : 0 ≤ p) (hw : p ≤ (2:ℝ)^W) (hW : 0 ≤ W)
    (hL : 0 < L) (hl : ‖φ u‖ / ρ ≤ (2:ℝ)^(-L))
    (hm : jetGaussNorm φ f ≤ M) (hf : f.totalDegree ≤ D)
    (hH : ⌈(W*(E*(D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)))/L⌉₊ ≤ H) :
    jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) ≤
      (2:ℝ)^(-40*P) := by
  have hM := (norm_nonneg _).trans ((jetGaussNorm_coeff φ f 0).trans hm)
  refine le_trans ?_ (jetManyFrames_absorb P M)
  apply jetManyPrecision hp hm hM hw (by positivity) hl
  have hv := (div_le_iff₀ hL).mp (Nat.ceil_le.mp hH)
  have hn : E*(f.totalDegree+J+1) ≤ E*(D+J+1) := Nat.mul_le_mul_left E (by omega)
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn :
    ((E*(f.totalDegree+J+1):ℕ):ℝ) ≤ (E*(D+J+1):ℕ)) hW
  linarith only [hv,hh,hL]

#print axioms jetTransport_final_forty
end Q484.CrystalFull
