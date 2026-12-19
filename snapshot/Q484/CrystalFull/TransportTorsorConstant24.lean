import Q484.CrystalFull.TransportTorsorArmsElim24

namespace Q484.CrystalFull
open Filter Q484.Crystal
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [Algebra ℤ_[p] (traceTransportBall K)]
    {O₂ : Type*} [CommRing O₂] {ι₀ : Type*}
    {R₁ : Type} [CommRing R₁] [IsDomain R₁] [CharZero R₁]
    (r : ℕ) (f : O₂ →+* traceTransportBall K)
    (u : ι₀ → Fin 4 → MvPolynomial (Fin 2) (traceTransportBall K))
    (v₂ : Fin 4 → MvPolynomial (Fin 2) O₂) (ii jj : ι₀)
    (Z Z' H : WeierstrassCurve (traceTransportBall K))
    [Z.IsElliptic] [Z'.IsElliptic] [H.IsElliptic]
    (X Y₂ : Matrix (Fin 2) (Fin 2) (traceTransportBall K))
    (f₁ : R₁ →+* K) (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1)
    (L₁ : WeierstrassCurve R₁) [L₁.IsElliptic]

theorem torsorConstantCurve24 {R₂ : Type} [CommRing R₂]
    (π₂ : traceTransportBall K →+* R₂) :
    ((jetModelUniversal L₁).map (traceIntegralConstant f₁ hf₁)).map π₂ =
      L₁.map (π₂.comp (f₁.codRestrict (traceTransportBall K) hf₁)) := by
  have center : (jetModelUniversal L₁).map (traceIntegralConstant f₁ hf₁) =
      L₁.map (f₁.codRestrict (traceTransportBall K) hf₁) := by
    have entry (a : R₁) (i : Fin 5) :
        traceIntegralConstant f₁ hf₁ (MvPowerSeries.C a + MvPowerSeries.X i) =
          (f₁.codRestrict (traceTransportBall K) hf₁) a := by
      apply Subtype.ext
      change f₁ (MvPowerSeries.constantCoeff (MvPowerSeries.C a + MvPowerSeries.X i)) = f₁ a
      rw [map_add, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X, add_zero]
    let eval := traceIntegralConstant (σ:=Fin 5) f₁ hf₁
    change (⟨eval (MvPowerSeries.C L₁.a₁ + MvPowerSeries.X 0),
      eval (MvPowerSeries.C L₁.a₂ + MvPowerSeries.X 1),
      eval (MvPowerSeries.C L₁.a₃ + MvPowerSeries.X 2),
      eval (MvPowerSeries.C L₁.a₄ + MvPowerSeries.X 3),
      eval (MvPowerSeries.C L₁.a₆ + MvPowerSeries.X 4)⟩ :
        WeierstrassCurve (traceTransportBall K)) = _
    unfold eval
    rw [entry, entry, entry, entry, entry]
    <;> rfl
  rw [center]
  <;> rfl

theorem torsorConstant24
    (arms : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      let J := (Ideal.span {(p : traceTransportBall K)})^(n+1)
      let R₂ := traceTransportBall K ⧸ J
      let π₂ := Ideal.Quotient.mk J
      let I := Ideal.span {(p:R₂)}
      torsorArmsAt24 I (p^(r*m))
        (L₁.map (π₂.comp (f₁.codRestrict (traceTransportBall K) hf₁)))
        (H.map π₂) (Z.map π₂) (Z'.map π₂)
        (fun z => MvPolynomial.map π₂ (u ii z)) (fun z => MvPolynomial.map π₂ (u jj z))
        (fun z => MvPolynomial.map π₂ (MvPolynomial.map f (v₂ z))) (X.map π₂) (Y₂.map π₂)) :
    torsorArmsElim24 (p:=p) r f u v₂ ii jj Z Z' H X Y₂ f₁ hf₁ L₁ := by
  unfold torsorArmsElim24
  filter_upwards [arms] with m hm
  intro n
  simpa only [torsorConstantCurve24 f₁ hf₁ L₁] using hm n

end Q484.CrystalFull
