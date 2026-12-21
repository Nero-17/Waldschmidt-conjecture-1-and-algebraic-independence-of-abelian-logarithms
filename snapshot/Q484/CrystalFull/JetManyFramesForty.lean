import Q484.CrystalFull.JetManyFramesSample
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Smooth
variable {σ ι τ F K R : Type*} [CommRing R] [Field F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι] [Fintype τ] [Nonempty τ]

theorem jetManyFrames_absorb (P M : ℝ) :
    (2:ℝ)^(-30*((40*P + Real.logb 2 (max 1 M))/30))*M ≤ (2:ℝ)^(-40*P) := by
  apply (mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) M)
    (by positivity : 0 ≤ (2:ℝ)^(-30*((40*P + Real.logb 2 (max 1 M))/30)))).trans
  have h := Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
    (by positivity : 0 < max (1:ℝ) M)
  conv_lhs => rhs; rw [← h]
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact le_of_eq (congrArg (fun z : ℝ => (2:ℝ)^z) (by ring))

set_option maxHeartbeats 2600000 in
theorem jetManyFrames_forty [NumberField F] (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : τ → Polynomial R) (hΔ : ∀ s, IsUnit ((Δ s).eval 0)) (he : ∀ s, (A s^3-27*B s^2).map φ = (Δ s).map i)
    (hc₄ : ∀ s, Polynomial.C (12:K) * (A s).map φ = (c₄ s).map i) 
    (ξi ξ₀ ξstar : ι → σ → Fin 2 → K)
    (U : τ → F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K)
    (frames : ∀ s, JetManyFrames (σ:=σ) φ (A s) (B s) (h s) i ρ (max (max ‖ξi‖ ‖ξ₀‖) ‖ξstar‖) (U s)) :
    let r := fun s => jetStandardBase (σ := σ) φ (A s) (B s) (h s)
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ d₀ r₀ k : ℕ, ∃ C₀ : ℝ, 0 < d₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (marked : ι → Bool) (n₀ : ℕ) (l : ι → ℤ) (Ω G : ι → Type*) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (a₁ a₃ b₂ : τ → PowerSeries R) (x y b : ι → PowerSeries R) (J : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (mark : ∀ j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β)),
    let ξ := jetManySample ξi ξ₀ ξstar marked n₀ l
    let T := jetPointFamily (jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval 0)/2) (fun j k => U (c j) u e *ᵥ ξ j k)
    let S := jetPointFamily (jetManyLongAt c e a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval u)/2) ξ
    ∀ D b₀ : ℕ, f.totalDegree ≤ D → 0 < b₀ →
    MvPolynomial.C (b₀ : F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
    ∀ W L P M : ℝ, 0 ≤ W → p ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ M → jetGaussNorm φ f ≤ M →
    let H := ⌈(W*(E*(D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)))/L⌉₊
    let Q := jetManyTransport c A B f u H
    let den := r₀^(D+H*k)*(H.factorial*d₀^H*b₀)
    let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+C₀*((D:ℝ)+H)
    0 < den ∧ Real.log den ≤ Real.log b₀ + cost ∧
    Q.totalDegree ≤ D+H*k ∧
    MvPolynomial.C (den : F) * Q ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
    (∀ ψ : F →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map ψ (MvPolynomial.C (den : F) * Q)))) ≤
      Real.log b₀ + Real.log (max 1 (simplexMass (MvPolynomial.map ψ f))) + 2*cost) ∧
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetManyTransport c A B f u H)))‖ ≤
      (2:ℝ)^(-40*P) := by
  intro r


  obtain ⟨E,hE⟩ := jetManyFrames_sample φ c A B h i hi hr hr' hp Δ c₄ hΔ he hc₄ ξi ξ₀ ξstar U frames
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,bound⟩ := hE u hu
  refine ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,?_⟩
  intro marked n₀ l Ω G _ _ _ _ a₁ a₃ b₂ x y b J d hj f mark ξ T S D b₀ hf hb hint W L P M hW hw hL hl hM hm
  have est := bound marked n₀ l Ω G a₁ a₃ b₂ x y b J d hj f mark D b₀ hf hb hint
    W L ((40*P + Real.logb 2 (max 1 M))/30) M hW hw hL hl hM hm
  dsimp only at est
  rw [show (30:ℝ)*((40*P + Real.logb 2 (max 1 M))/30) = 40*P + Real.logb 2 (max 1 M) by ring] at est
  exact ⟨est.1,est.2.1,est.2.2.1,est.2.2.2.1,est.2.2.2.2.1,
    est.2.2.2.2.2.trans (jetManyFrames_absorb P M)⟩

#print axioms jetManyFrames_forty
end Q484.CrystalFull
