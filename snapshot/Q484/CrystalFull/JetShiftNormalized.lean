import Q484.CrystalFull.JetShiftLong
import Q484.CrystalFull.JetShiftGaugeFlow
import Q484.CrystalFull.JetShiftGaugeNormalized

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι F K R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

set_option maxHeartbeats 1100000 in
theorem jetShiftNormalized (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p q N : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : Polynomial R) (hΔ : IsUnit (Δ.eval 0)) (he : (A^3-27*B^2).map φ = Δ.map i)
    (hc₄ : Polynomial.C (12:K) * A.map φ = c₄.map i)
    {τ : Type*} [Fintype τ]
    (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries τ K))
    (a v : τ → K) {s : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) (hs' : s < 1)
    (ha : ∀ t, ‖a t‖ ≤ s) (hv : ∀ t, ‖v t‖ ≤ 1)
    (hP : ∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 (q*d.degree))
    (hW : ∀ i j d, ‖coeff d (W i j)‖ ≤ max 1 (q*d.degree))
    (inv : P.map (Q484.Crystal.traceTransportValue a) * W.map (Q484.Crystal.traceTransportValue a) = 1)
    (b₂ : PowerSeries R) :
    let L := jetShiftShort P W a v (jetLongSeries i b₂)
    let bound := (jetShiftGauge_normalized i hi b₂ P W a v hq hs hs' ha hv hP hW inv).2.1
    let r := jetStandardBase (σ := σ) φ A B h
    (jetShiftMatrix P a v).map PowerSeries.derivative =
      jetShiftLongConnection (jetLongSeries i b₂) r.α r.β r.k * jetShiftMatrix P a v →
    ∃ E : ℕ, ∀ (u : F) (hu : ‖φ u‖ < ρ),
    ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (Ω G : Type*) [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]
    (a₁ a₃ : PowerSeries R) (x y b : ι → PowerSeries R) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (ξ : ι → σ → Fin 2 → K)
    (mark : ∀ j, let z := jetLongNumerator a₁ a₃ b₂ (x j) (y j) (b j); Nonempty (JetMarkedSection K Ω G (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) r.c r.B r.α r.β))
    (hξ : ∀ j t k, ‖ξ j t k‖ ≤ N),
    let conv := fun i j => jetShiftConvergent (φ u) (hu.trans hr') (L i j) (bound i j)
    let T := jetPointFamily (jetLongAt (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval 0)/2) (fun j k => (jetEndpointMatrix (φ u) L conv)⁻¹ *ᵥ ξ j k)
    let S := jetPointFamily (jetLongAt e a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval u)/2) ξ
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetStandardTransport A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro L bound r hflow
  let D := max ‖(12:K)⁻¹‖ (q/(1-s)^2*‖(12:K)⁻¹‖)
  obtain ⟨E,hE⟩ := jetShiftLong (σ:=σ) (ι:=ι) (q:=D*(q/(1-s)^2)*D) (N:=N)
    φ A B h i hi hr hr' hp Δ c₄ hΔ he hc₄
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨e,ex,es,estimate⟩ := hE u hu
  refine ⟨e,ex,es,?_⟩
  intro Ω G _ _ _ _ a₁ a₃ x y b J H d hj f ξ mark hξ
  exact estimate Ω G a₁ a₃ b₂ x y b J H d hj f L ξ mark
    (jetShiftShort_flow P W a v _ _ _ _ hflow)
    (jetShiftShort_init P W a v _ hq hs hs' ha hP inv) bound hξ

end Q484.CrystalFull
