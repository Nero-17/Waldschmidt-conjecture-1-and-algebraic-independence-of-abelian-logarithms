import Q484.HeightComplex.TaylorJet
import Q484.PositiveSection.ZeroDeriv

open Filter Topology
namespace Q484.Height
open Q484.Readout Q484.FourierCut Q484.Mixed MvPolynomial Q484.PositiveSection
noncomputable section
set_option maxHeartbeats 1800000

variable {K ρ U : Type} [Field K] [Algebra K ℂ] [Fintype ρ] {n : ℕ}

omit [Algebra K ℂ] in
theorem taylorWordX (W : Fin n → ρ → MvPolynomial ρ K) (i : Fin n) (j : ρ) :
    zeroWordD W i (X j) = W i j := by
  rw [zeroWordD_apply, Finset.sum_eq_single j, pderiv_X_self, mul_one]
  · intro a _ h
    rw [pderiv_X_of_ne (Ne.symm h), mul_zero]
  · simp

theorem taylorGeneratorJet (W : Fin n → ρ → MvPolynomial ρ K)
    (q : U → MvPolynomial ρ K) (g : (Fin n → ℂ) → ρ → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (fun z => g z j) 0)
    (hd : ∀ (z : Fin n → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => g (a • z) j)
        (∑ i, z i * aeval (g (t • z)) (W i j)) t)
    (u : U) (v : Fin n → Fin n → ℂ) (p : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f p)
    (he : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      f (p + ∑ j, z j • v j) = aeval (g z) (q u))
    (k : Fin n → ℕ) :
    holoMultiDeriv v k f p / (∏ j, ((k j).factorial : ℂ)) =
      aeval (g 0) (mixedJetPoly W q u k) := by
  have hW : ∀ i j, aeval X (W i j) = zeroWordD W i (X j) := by
    intro i j
    rw [aeval_X_left, AlgHom.id_apply, taylorWordX]
  have hD (z : Fin n → ℂ) (s : MvPolynomial ρ K) :
      ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt (fun a : ℂ => aeval (g (a • z)) s)
        (∑ i, z i * aeval (g (t • z)) (zeroWordD W i s)) t := by
    induction s using MvPolynomial.induction_on with
    | C c =>
      simp only [AlgHom.commutes, show (C c : MvPolynomial ρ K) =
          algebraMap K (MvPolynomial ρ K) c from rfl, Derivation.map_algebraMap,
        map_zero, mul_zero, Finset.sum_const_zero]
      exact Eventually.of_forall fun t => hasDerivAt_const t _
    | add a b ia ib =>
      filter_upwards [ia,ib] with t h₁ h₂
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      exact h₁.add h₂
    | mul_X a j ia =>
      filter_upwards [ia,hd z j] with t h₁ h₂
      simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, taylorWordX,
        map_add, mul_add, Finset.sum_add_distrib]
      convert h₁.mul h₂ using 1
      rw [Finset.sum_mul, Finset.mul_sum]
      simp only [mul_comm, mul_left_comm, add_comm]
  have hg (s : MvPolynomial ρ K) : AnalyticAt ℂ (fun z => aeval (g z) s) 0 := by
    induction s using MvPolynomial.induction_on with
    | C c => simp only [aeval_C]; exact analyticAt_const
    | add a b ia ib => simp only [map_add]; exact ia.add ib
    | mul_X a j ia => simp only [map_mul, aeval_X]; exact ia.mul (ha j)
  have e := taylorMixedJet W q X (zeroWordD W) hW (aeval (g 0))
    (fun s z => aeval (g z) s) (fun _ => rfl) hD u v p f hf (hg _)
    (by simpa only [aeval_X_left, AlgHom.id_apply] using he) k
  simpa only [aeval_X] using e

end
end Q484.Height
