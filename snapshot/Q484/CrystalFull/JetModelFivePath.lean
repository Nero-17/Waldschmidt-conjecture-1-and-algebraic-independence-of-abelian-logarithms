import Q484.CrystalFull.JetModelFive
import Q484.CrystalFull.JetModelUniversal
import Q484.CrystalFull.JetModelPath
import Q484.CrystalFull.JetModelInvariantLong

namespace Q484.CrystalFull
variable {R F K S : Type*} [CommRing R] [CommRing S] [NormedField K] [CharZero K]
    [Field F] [CharZero F]

set_option maxHeartbeats 1300000 in
theorem jetModelFive_path (φ : F →+* K) (i : R →+* K) (hi : ∀ x, ‖i x‖ ≤ 1)
    (f : S →+* K) (L : WeierstrassCurve S)
    (c d : Fin 5 → R) (C D : Fin 5 → F)
    [((jetModelFive c d).map (Polynomial.evalRingHom 0)).IsElliptic]
    (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D = i ∘ d)
    (close : ∀ k, ‖i (c k) - f (jetModelCoeffs L k)‖ < 1) :
    let J := jetModelFive c d
    let W := jetModelPolynomial L f
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    let a := fun k => i (c k) - f (jetModelCoeffs L k)
    let v := fun k => i (d k)
    (A^3-27*B^2).eval 0 ≠ 0 ∧ IsUnit (J.Δ.eval 0) ∧
      (A^3-27*B^2).map φ = J.Δ.map i ∧
      Polynomial.C (12:K) * A.map φ = J.c₄.map i ∧
      ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ (∀ k, ‖a k‖ ≤ s) ∧ (∀ k, ‖v k‖ ≤ 1) ∧
      MvPolynomial.aeval (jetShiftLine a v) (W.b₂ * MvPolynomial.C (12:K)⁻¹) =
        jetLongSeries i (Polynomial.aeval (PowerSeries.X : PowerSeries R) J.b₂) ∧
      MvPolynomial.aeval (jetShiftLine a v) (W.c₄ * MvPolynomial.C (12:K)⁻¹) =
        Polynomial.aeval (PowerSeries.X : PowerSeries K) (A.map φ) ∧
      MvPolynomial.aeval (jetShiftLine a v) (W.c₆ * MvPolynomial.C (216:K)⁻¹) =
        Polynomial.aeval (PowerSeries.X : PowerSeries K) (B.map φ) := by
  intro J W A B a v
  have eq : (jetModelFive C D).map (Polynomial.mapRingHom φ) =
      (jetModelFive c d).map (Polynomial.mapRingHom i) := by
    rw [jetModelFive_map,jetModelFive_map,eqC,eqD]
  obtain ⟨h,hΔ,he,h₄,h₆⟩ := jetModelInvariant_long φ i (jetModelFive c d) (jetModelFive C D)
    (congrArg WeierstrassCurve.a₁ eq) (congrArg WeierstrassCurve.a₂ eq)
    (congrArg WeierstrassCurve.a₃ eq) (congrArg WeierstrassCurve.a₄ eq)
    (congrArg WeierstrassCurve.a₆ eq)
  obtain ⟨s,hs,hs',ha,hv,ev⟩ := jetModelLine i hi c d (fun k => f (jetModelCoeffs L k)) close
  exact ⟨h,hΔ,he,h₄,s,hs,hs',ha,hv,jetModelPath φ A B i J W a v h₄ h₆
    (ev 0) (ev 1) (ev 2) (ev 3) (ev 4)⟩

end Q484.CrystalFull
