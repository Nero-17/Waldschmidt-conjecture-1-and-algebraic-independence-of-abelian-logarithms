import Q484.CrystalFull.JetTransportLong
import Q484.CrystalFull.JetShiftGaugeFrame
import Q484.CrystalFull.JetStandardIntegral

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι F K R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

set_option maxHeartbeats 1100000 in
theorem jetShiftLong (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p q N : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : Polynomial R) (hΔ : IsUnit (Δ.eval 0)) (he : (A^3-27*B^2).map φ = Δ.map i)
    (hc₄ : Polynomial.C (12:K) * A.map φ = c₄.map i) :
    let r := jetStandardBase (σ := σ) φ A B h
    ∃ E : ℕ, ∀ (u : F) (hu : ‖φ u‖ < ρ),
    ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (Ω G : Type*) [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]
    (a₁ a₃ b₂ : PowerSeries R) (x y b : ι → PowerSeries R) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries K)) (ξ : ι → σ → Fin 2 → K)
    (mark : ∀ j, let z := jetLongNumerator a₁ a₃ b₂ (x j) (y j) (b j); Nonempty (JetMarkedSection K Ω G (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) r.c r.B r.α r.β))
    (hl : L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * L)
    (init : L.map PowerSeries.constantCoeff = 1)
    (bound : ∀ i j (n : ℕ), ‖PowerSeries.coeff n (L i j)‖ ≤ q*((n:ℝ)+1))
    (hξ : ∀ j t k, ‖ξ j t k‖ ≤ N),
    let conv := fun i j => jetShiftConvergent (φ u) (hu.trans hr') (L i j) (bound i j)
    let T := jetPointFamily (jetLongAt (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval 0)/2) (fun j k => (jetEndpointMatrix (φ u) L conv)⁻¹ *ᵥ ξ j k)
    let S := jetPointFamily (jetLongAt e a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval u)/2) ξ
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetStandardTransport A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro r
  obtain ⟨E,hE⟩ := jetTransport_long (σ:=σ) (ι:=ι) (q:=2*q) (N:=q/(1-ρ)^2*N)
    φ A B h i hi hr hr' hp Δ c₄ hΔ he hc₄
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨e,ex,es,estimate⟩ := hE u hu
  refine ⟨e,ex,es,?_⟩
  have hc : r.c ∈ jetConvergent (φ u) := by
    apply jetShiftConvergent (φ u) (hu.trans hr') r.c (q := ‖(24:K)⁻¹‖)
    intro n
    have hn := (jetStandard_integral (σ:=σ) φ A B h i hi zero_lt_one le_rfl Δ c₄ hΔ he hc₄).2 n
    rw [one_pow,mul_one] at hn
    exact hn.trans (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  intro Ω G _ _ _ _ a₁ a₃ b₂ x y b J H d hj f L ξ mark hl init bound hξ
  let c : jetConvergent (φ u) := ⟨r.c,hc⟩
  let a := fun j => jetShiftFrame (φ u) (hu.trans hr') L hl init bound c (ξ j)
  exact estimate Ω G a₁ a₃ b₂ x y b J H d hj f a mark (fun _ => rfl) (fun _ => hl)
    (fun _ k l => jetShiftPositive (L k l) (bound k l))
    (fun j => jetShiftGauge_frame (φ u) hu.le hr' L hl init bound c (ξ j) (hξ j))

end Q484.CrystalFull
