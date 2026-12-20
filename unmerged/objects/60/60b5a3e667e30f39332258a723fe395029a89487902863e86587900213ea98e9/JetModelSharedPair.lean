import Q484.Tensor.LocalPath
import Q484.CrystalFull.JetModelSharedCut
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Smooth
variable {σ ι τ F K R : Type*} [CommRing R] [Field F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι] [Fintype τ] [Nonempty τ]
set_option maxHeartbeats 2900000 in
theorem jetModelSharedPair [NumberField F] (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0)
    (i : R →+* K) (ρ p : ℝ)
    (ξi ξ₀ ξstar : ι → σ → Fin 2 → K)
    (U : τ → F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K)
    (window : JetModelFortyWindow φ c A B h i ρ p ξi ξ₀ ξstar U) :
    let r := fun s => jetStandardBase (σ := σ) φ (A s) (B s) (h s)
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (Ω G : ι → Type) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (a₁ a₃ b₂ : τ → PowerSeries R) (x y b : ι → PowerSeries R) (J : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (mark : ∀ j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β)),
    let ξ := ξstar
    let T := jetPointFamily (jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval 0)/2) (fun j k => U (c j) u e *ᵥ ξ j k)
    let S := jetPointFamily (jetManyLongAt c e a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval u)/2) ξ
    ∀ D b₀ : ℕ, f.totalDegree ≤ D → 0 < b₀ →
    MvPolynomial.C (b₀ : F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
    ∀ W L P M : ℝ, 0 ≤ W → p ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ M → jetGaussNorm φ f ≤ M →
    ∀ H : ℕ, W*(E*(D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)) ≤ H*L →

    ∀ (raw poly : K) (m : ℝ), 0 ≤ P → 0 ≤ m → ‖raw‖ ≤ (2:ℝ)^m →
    raw = coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) →
    poly = coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetManyTransport c A B f u H))) →
    Q484.Tensor.localPair ((2:ℝ)^m) ((2:ℝ)^(-40*P)) raw poly := by
  have w := JetModelFortyWindow.sharedCut φ c A B h i ρ p ξi ξ₀ ξstar U window
  unfold JetModelSharedCut at w
  intro r
  obtain ⟨E,hE⟩ := w
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,e,ex,es,bound⟩ := hE u hu
  refine ⟨e,ex,es,?_⟩
  intro Ω G _ _ _ _ a₁ a₃ b₂ x y b J d hj f mark ξ T S D b₀ hf hb hint W L P M hW hw hL hl hM hm H hH raw poly m hP hmp hraw eqr eqp
  have close : ‖raw - poly‖ ≤ (2:ℝ)^(-40*P) := by
    rw [eqr,eqp]
    exact (bound (fun _ => false) 0 0 Ω G a₁ a₃ b₂ x y b J d hj f mark D b₀ hf hb hint W L P M hW hw hL hl hM hm H hH).2.2.2.2.2
  refine ⟨hraw,?_,close⟩
  have small := close.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (show -40*P ≤ m by linarith))
  have aux := IsUltrametricDist.norm_add_le_max raw (-(raw-poly))
  rw [show raw + -(raw-poly) = poly by abel,norm_neg] at aux
  exact aux.trans (max_le hraw small)

#print axioms jetModelSharedPair
end Q484.CrystalFull
