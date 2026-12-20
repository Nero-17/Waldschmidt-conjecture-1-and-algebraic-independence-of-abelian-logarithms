import Q484.CrystalFull.JetModelFortyWindow
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Smooth
variable {σ ι τ F K R : Type*} [CommRing R] [Field F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι] [Fintype τ] [Nonempty τ]
def JetModelSharedCut [NumberField F] (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0)
    (i : R →+* K) (ρ p : ℝ)
    (ξi ξ₀ ξstar : ι → σ → Fin 2 → K)
    (U : τ → F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K) : Prop :=
    let r := fun s => jetStandardBase (σ := σ) φ (A s) (B s) (h s)
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ d₀ r₀ k : ℕ, ∃ C₀ : ℝ, 0 < d₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (marked : ι → Bool) (n₀ : ℕ) (l : ι → ℤ) (Ω G : ι → Type) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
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
    ∀ H : ℕ, W*(E*(D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)) ≤ H*L →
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
      (2:ℝ)^(-40*P)

set_option maxHeartbeats 2600000 in
theorem JetModelFortyWindow.sharedCut [NumberField F] (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0)
    (i : R →+* K) (ρ p : ℝ)
    (ξi ξ₀ ξstar : ι → σ → Fin 2 → K)
    (U : τ → F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K)
    (window : JetModelFortyWindow φ c A B h i ρ p ξi ξ₀ ξstar U) : JetModelSharedCut φ c A B h i ρ p ξi ξ₀ ξstar U := by
  unfold JetModelSharedCut
  unfold JetModelFortyWindow at window
  intro r
  obtain ⟨E,hE⟩ := window
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,bound⟩ := hE u hu
  refine ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,?_⟩
  intro marked n₀ l Ω G _ _ _ _ a₁ a₃ b₂ x y b J d hj f mark ξ T S D b₀ hf hb hint W L P M hW hw hL hl hM hm H hH
  let P' := ((H:ℝ)*L - W*(E*(D+J+1) : ℕ) - Real.logb 2 (max 1 M))/40
  have le : P ≤ P' := by unfold P'; linarith
  have eq : ⌈(W*(E*(D+J+1) : ℕ) + (40*P' + Real.logb 2 (max 1 M)))/L⌉₊ = H := by
    rw [show (W*(E*(D+J+1) : ℕ) + (40*P' + Real.logb 2 (max 1 M)))/L = (H:ℝ) from
      (div_eq_iff hL.ne').mpr (by unfold P'; ring)]
    simp
  have est := bound marked n₀ l Ω G a₁ a₃ b₂ x y b J d hj f mark D b₀ hf hb hint W L P' M hW hw hL hl hM hm
  dsimp only at est
  rw [eq] at est
  exact ⟨est.1,est.2.1,est.2.2.1,est.2.2.2.1,est.2.2.2.2.1,
    est.2.2.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))⟩

#print axioms JetModelFortyWindow.sharedCut
end Q484.CrystalFull
