import Q484.CrystalFull.JetManyLong
import Q484.CrystalFull.JetHeightManyCleared
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Smooth
variable {σ ι τ F K R : Type*} [CommRing R] [Field F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι] [Fintype τ] [Nonempty τ]
set_option maxHeartbeats 2600000 in
theorem jetManyGlobal [NumberField F] (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p q N : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : τ → Polynomial R) (hΔ : ∀ s, IsUnit ((Δ s).eval 0)) (he : ∀ s, (A s^3-27*B s^2).map φ = (Δ s).map i)
    (hc₄ : ∀ s, Polynomial.C (12:K) * (A s).map φ = (c₄ s).map i) :
    let r := fun s => jetStandardBase (σ := σ) φ (A s) (B s) (h s)
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ d₀ r₀ k : ℕ, ∃ C₀ : ℝ, 0 < d₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (Ω G : ι → Type*) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (a₁ a₃ b₂ : τ → PowerSeries R) (x y b : ι → PowerSeries R) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (a : ι → JetFrameData σ K (φ u))
    (mark : ∀ j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β))
    (hc : ∀ j, (a j).c.val = (r (c j)).c)
    (hl : ∀ j, (a j).L.map PowerSeries.derivative = !![(r (c j)).α,(r (c j)).β;-(r (c j)).k,-(r (c j)).α] * (a j).L)
    (hL : ∀ j b k (n : ℕ), 0 < n → ‖PowerSeries.coeff n ((a j).L b k)‖ ≤ q*n)
    (hv : ∀ j t b, ‖((a j).B *ᵥ (a j).ξ t) b‖ ≤ N),
    let T := jetPointFamily (jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval 0)/2) (fun j k => (a j).B *ᵥ (a j).ξ k)
    let S := jetPointFamily (jetManyLongAt c e a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval u)/2) (fun j => (a j).ξ)
    ∀ D b₀ : ℕ, f.totalDegree ≤ D → 0 < b₀ →
    MvPolynomial.C (b₀ : F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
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
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro r
  obtain ⟨E,hE⟩ := jetManyLong (σ:=σ) (q:=q) (N:=N) φ c A B h i hi hr hr' hp Δ c₄ hΔ he hc₄
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨e,ex,es,bound⟩ := hE u hu
  obtain ⟨d₀,r₀,k,C₀,hd,hr₀,hC,hglobal⟩ := jetManyTransport_cleared_family c A B u
  refine ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,?_⟩
  intro Ω G _ _ _ _ a₁ a₃ b₂ x y b J H d hj f a mark hc hl hL hv T S D b₀ hf hb hi'
  obtain ⟨hp',hlog,hf'⟩ := hglobal D H b₀ hb
  have ha := hf' F (RingHom.id F) f hf hi'
  simp only [Polynomial.map_id, RingHom.id_apply] at ha
  exact ⟨hp',hlog,ha.1,ha.2.1,ha.2.2,bound Ω G a₁ a₃ b₂ x y b J H d hj f a mark hc hl hL hv⟩
#print axioms jetManyGlobal
end Q484.CrystalFull
