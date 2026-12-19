import Q484.CrystalFull.JetShiftComparison
import Q484.CrystalFull.TransportOpenDisk

namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal
universe u
variable {σ ι F R : Type*} [CommRing R] [Field F] [CharZero F]
    {K τ R₀ : Type u} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

    [Fintype τ] {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R₀] [Algebra ℤ_[ℓ] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(ℓ:R₀)}) R₀]
    [IsAdicComplete (Ideal.span {(ℓ:MvPowerSeries τ R₀)}) (MvPowerSeries τ R₀)]
    [IsAdicComplete (Ideal.span {(ℓ:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 5500000 in
theorem jetShiftOpenDisk (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p N : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : Polynomial R) (hΔ : IsUnit (Δ.eval 0)) (he : (A^3-27*B^2).map φ = Δ.map i)
    (hc₄ : Polynomial.C (12:K) * A.map φ = c₄.map i)
    (J₀ : WeierstrassCurve.Affine (MvPowerSeries τ R₀)) [J₀.IsElliptic]
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries τ R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (a v : τ → K) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (ha : ∀ t, ‖a t‖ ≤ s) (hv : ∀ t, ‖v t‖ ≤ 1)
    (b₂ : PowerSeries R)
    (c U V : MvPolynomial τ K)
    :
    let rel := trace_transport_power_related J₀ r hq hpow
    let D := (rel.matrix hu).map constantCoeff
    let q := ℓ^r
    let M := fun i : τ => (traceCompleteConnection J₀ hu
      ((pderiv i : Derivation R₀ (MvPowerSeries τ R₀) (MvPowerSeries τ R₀)).restrictScalars ℤ_[ℓ])).map
        (MvPowerSeries.map f)

    ∀ _sys : ∀ k, MvPolynomial.aeval (X : τ → MvPowerSeries τ K) (U^3-27*V^2) • M k =
      (jetShiftNumerator c U V k).map (MvPolynomial.aeval (X : τ → MvPowerSeries τ K)),
    ∀ (hc : MvPolynomial.aeval (jetShiftLine a v) c = jetLongSeries i b₂),
    ∀ (hU : MvPolynomial.aeval (jetShiftLine a v) U =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (A.map φ)),
    ∀ (hV : MvPolynomial.aeval (jetShiftLine a v) V =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (B.map φ)),
    ∃ V₀ : Matrix (Fin 2) (Fin 2) K, (∀ i j, ‖V₀ i j‖ ≤ 1) ∧
      V₀ * D.map f = (q:K) • 1 ∧
    ∃ P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries τ K),
    P.map constantCoeff = 1 ∧ W.map constantCoeff = 1 ∧ P * W = 1 ∧ W * P = 1 ∧
    (∀ t, P.map (pderiv t) = M t * P) ∧
      (∀ (t : τ → K) (ht : ∀ i, ‖t i‖ < 1),
      (P.map (traceTransportValue t)).det = 1 ∧
      P.map (traceTransportValue t) * W.map (traceTransportValue t) = 1 ∧
      W.map (traceTransportValue t) * P.map (traceTransportValue t) = 1 ∧
      ∃ N : ℕ, ∃ l : TraceFrobRelated ℓ (r*N) (J₀.map (traceIntegralEval f hf t ht))
        (J₀.map (traceIntegralConstant f hf)),
        ((q:K)⁻¹ • V₀)^N * (l.matrix hball).map (traceTransportBall K).subtype =
          W.map (traceTransportValue t)) ∧
    let r := jetStandardBase (σ := σ) φ A B h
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
    let comparison := Q484.Crystal.traceGauge (-(i (PowerSeries.constantCoeff b₂)/12)) *
      P.map (Q484.Crystal.traceTransportValue a) *
      (W.map (Q484.Crystal.traceTransportValue (a+φ u•v)) * Q484.Crystal.traceGauge (e b₂/12))
    let T := jetPointFamily (jetLongAt (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval 0)/2) (fun j k => comparison *ᵥ ξ j k)
    let S := jetPointFamily (jetLongAt e a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval u)/2) ξ
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetStandardTransport A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro rel D q M sys hc hU hV
  obtain ⟨V₀,vb,vd,P,W,init,iniw,pw,wp,ode,_,coef,ev⟩ :=
    transport_open_disk J₀ hq hpow hx hu hball f hf inj hℓ hπ
  refine ⟨V₀,vb,vd,P,W,init,iniw,pw,wp,ode,ev,?_⟩
  have q1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq.le
  refine jetShiftComparison (σ:=σ) (ι:=ι) (N:=N) φ A B h i hi hr hr' hp Δ c₄ hΔ he hc₄
    P W a v q1 hs hs' ha hv (fun j k d => (coef j k d).1) (fun j k d => (coef j k d).2)
    (ev a (fun j => (ha j).trans_lt hs')).2.1 b₂ c U V ?_ hc hU hV ?_
  · intro k
    rw [ode,← smul_mul_assoc,sys]
  · intro u hu
    refine (ev _ ?_).2.1
    intro j
    change ‖a j + φ u * v j‖ < 1
    apply lt_of_le_of_lt _ (max_lt hs' (hu.trans hr'))
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul]
    exact max_le_max (ha j) (mul_le_of_le_one_right (norm_nonneg _) (hv j))

end Q484.CrystalFull
