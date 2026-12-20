import Q484.CrystalFull.JetShiftOpenDisk
import Q484.CrystalFull.JetModelFivePath
import Q484.CrystalFull.TransportShiftSystem

namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal
variable {σ ι F R : Type*} [CommRing R] [Field F] [CharZero F]
    {K R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

    {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R₀] [Algebra ℤ_[ℓ] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(ℓ:R₀)}) R₀]
    [IsAdicComplete (Ideal.span {(ℓ:MvPowerSeries (Fin 5) R₀)}) (MvPowerSeries (Fin 5) R₀)]
    [IsAdicComplete (Ideal.span {(ℓ:traceTransportBall K)}) (traceTransportBall K)]
set_option backward.isDefEq.respectTransparency true
def JetModelTail (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0) (i : R →+* K) (ρ p N : ℝ)
    (a v : Fin 5 → K) (a₁ a₃ b₂ : PowerSeries R)
    (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K)) : Prop :=
    let r := jetStandardBase (σ := σ) φ A B h
    ∃ E : ℕ, ∀ (u : F) (hu : ‖φ u‖ < ρ),
    ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (Ω G : Type*) [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]
    (x y b : ι → PowerSeries R) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (ξ : ι → σ → Fin 2 → K)
    (mark : ∀ j, let z := jetLongNumerator a₁ a₃ b₂ (x j) (y j) (b j); Nonempty (JetMarkedSection K Ω G (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) r.c r.B r.α r.β))
    (hξ : ∀ j t k, ‖ξ j t k‖ ≤ N),
    let comparison := Q484.Crystal.traceGauge (-(i (PowerSeries.constantCoeff b₂)/12)) *
      P.map (Q484.Crystal.traceTransportValue a) *
      (W.map (Q484.Crystal.traceTransportValue (a+φ u•v)) * Q484.Crystal.traceGauge (e b₂/12))
    let T := jetPointFamily (jetLongAt (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval 0)/2) (fun j k => comparison *ᵥ ξ j k)
    let S := jetPointFamily (jetLongAt e a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval u)/2) ξ
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetStandardTransport A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1)

set_option maxHeartbeats 5500000 in
theorem jetModelOpenDisk (φ : F →+* K) (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p N : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀) [L.IsElliptic]
    (c d : Fin 5 → R) (C D : Fin 5 → F)
    [((jetModelFive c d).map (Polynomial.evalRingHom 0)).IsElliptic]
    (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D = i ∘ d)
    (close : ∀ k, ‖i (c k) - f (jetModelCoeffs L k)‖ < 1)
    (h : (((jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹)^3 -
      27*((jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹)^2).eval 0 ≠ 0) :
    let J := jetModelFive c d
    let W := jetModelPolynomial L f
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    let a := fun k => i (c k) - f (jetModelCoeffs L k)
    let v := fun k => i (d k)
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J.b₂
    let a₁ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J.a₁
    let a₃ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J.a₃
    let c' := W.b₂ * MvPolynomial.C (12:K)⁻¹
    let U := W.c₄ * MvPolynomial.C (12:K)⁻¹
    let V := W.c₆ * MvPolynomial.C (216:K)⁻¹
    let rel := trace_transport_power_related (jetModelUniversal L) r hq hpow
    let D := (rel.matrix hu).map constantCoeff
    let q := ℓ^r
    let M := fun i : (Fin 5) => (traceCompleteConnection (jetModelUniversal L) hu
      ((pderiv i : Derivation R₀ (MvPowerSeries (Fin 5) R₀) (MvPowerSeries (Fin 5) R₀)).restrictScalars ℤ_[ℓ])).map
        (MvPowerSeries.map f)

    ∃ V₀ : Matrix (Fin 2) (Fin 2) K, (∀ i j, ‖V₀ i j‖ ≤ 1) ∧
      V₀ * D.map f = (q:K) • 1 ∧
    ∃ P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K),
    P.map constantCoeff = 1 ∧ W.map constantCoeff = 1 ∧ P * W = 1 ∧ W * P = 1 ∧
    (∀ t, P.map (pderiv t) = M t * P) ∧
      (∀ (t : (Fin 5) → K) (ht : ∀ i, ‖t i‖ < 1),
      (P.map (traceTransportValue t)).det = 1 ∧
      P.map (traceTransportValue t) * W.map (traceTransportValue t) = 1 ∧
      W.map (traceTransportValue t) * P.map (traceTransportValue t) = 1 ∧
      ∃ N : ℕ, ∃ l : TraceFrobRelated ℓ (r*N) ((jetModelUniversal L).map (traceIntegralEval f hf t ht))
        ((jetModelUniversal L).map (traceIntegralConstant f hf)),
        ((q:K)⁻¹ • V₀)^N * (l.matrix hball).map (traceTransportBall K).subtype =
          W.map (traceTransportValue t)) ∧
    JetModelTail (σ:=σ) (ι:=ι) φ A B h i ρ p N a v a₁ a₃ b₂ P W := by
  intro J W A B a v b₂ a₁ a₃ c' U V rel D₀ q M
  obtain ⟨_,hΔ,he,h₄,s,hs,hs',ha,hv,hc,hU,hV⟩ :=
    jetModelFive_path φ i hi f L c d C D eqC eqD close
  have sys := transportShift_system (jetModelUniversal L) hu f W (jetModelUniversal_map L f)
  obtain ⟨V₀,vb,vd,P,Z,init,iniw,pw,wp,ode,ev,E,tail⟩ :=
    jetShiftOpenDisk (σ:=σ) (ι:=ι) (N:=N) φ A B h i hi hr hr' hp J.Δ J.c₄ hΔ he h₄
      (jetModelUniversal L) hq hpow hx hu hball f hf inj hℓ hπ a v hs hs' ha hv b₂ c' U V sys hc hU hV
  refine ⟨V₀,vb,vd,P,Z,init,iniw,pw,wp,ode,ev,E,?_⟩
  intro u hu'
  obtain ⟨e,ex,es,t⟩ := tail u hu'
  refine ⟨e,ex,es,?_⟩
  intro Ω G _ _ _ _
  exact t Ω G a₁ a₃

end Q484.CrystalFull
