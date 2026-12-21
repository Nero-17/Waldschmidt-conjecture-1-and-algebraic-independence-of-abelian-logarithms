import Q484.CrystalFull.JetDiscIntegral
import Q484.CrystalFull.JetLongSeries
import Q484.CrystalFull.JetShiftPolynomial

namespace Q484.CrystalFull
open WeierstrassCurve
variable {τ R F K : Type*} [CommRing R] [Field F] [NormedField K] [CharZero K]

theorem jetModelPath_invariants {L S T : Type*} [CommRing L] [CommRing S] [CommRing T]
    (W : WeierstrassCurve L) (J : WeierstrassCurve S) (f : L →+* T) (g : S →+* T)
    (h₁ : f W.a₁ = g J.a₁) (h₂ : f W.a₂ = g J.a₂) (h₃ : f W.a₃ = g J.a₃)
    (h₄ : f W.a₄ = g J.a₄) (h₆ : f W.a₆ = g J.a₆) :
    f W.b₂ = g J.b₂ ∧ f W.c₄ = g J.c₄ ∧ f W.c₆ = g J.c₆ := by
  simp only [WeierstrassCurve.c₄,WeierstrassCurve.c₆,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,map_pow,map_add,map_neg,map_sub,map_mul,
    map_ofNat,h₁,h₂,h₃,h₄,h₆,and_self]

theorem jetModelPath (φ : F →+* K) (A B : Polynomial F) (i : R →+* K)
    (J : WeierstrassCurve (Polynomial R)) (W : WeierstrassCurve (MvPolynomial τ K))
    (a v : τ → K)
    (hc₄ : Polynomial.C (12:K) * A.map φ = J.c₄.map i)
    (hc₆ : Polynomial.C (216:K) * B.map φ = J.c₆.map i)
    (h₁ : MvPolynomial.aeval (jetShiftLine a v) W.a₁ =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (J.a₁.map i))
    (h₂ : MvPolynomial.aeval (jetShiftLine a v) W.a₂ =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (J.a₂.map i))
    (h₃ : MvPolynomial.aeval (jetShiftLine a v) W.a₃ =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (J.a₃.map i))
    (h₄ : MvPolynomial.aeval (jetShiftLine a v) W.a₄ =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (J.a₄.map i))
    (h₆ : MvPolynomial.aeval (jetShiftLine a v) W.a₆ =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (J.a₆.map i)) :
    MvPolynomial.aeval (jetShiftLine a v) (W.b₂ * MvPolynomial.C (12:K)⁻¹) =
      jetLongSeries i (Polynomial.aeval (PowerSeries.X : PowerSeries R) J.b₂) ∧
    MvPolynomial.aeval (jetShiftLine a v) (W.c₄ * MvPolynomial.C (12:K)⁻¹) =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (A.map φ) ∧
    MvPolynomial.aeval (jetShiftLine a v) (W.c₆ * MvPolynomial.C (216:K)⁻¹) =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (B.map φ) := by
  let f : MvPolynomial τ K →ₐ[K] PowerSeries K := MvPolynomial.aeval (jetShiftLine a v)
  let g : Polynomial K →ₐ[K] PowerSeries K := Polynomial.aeval (PowerSeries.X : PowerSeries K)
  obtain ⟨hb,hu,hv⟩ := jetModelPath_invariants W J f.toRingHom
    (g.toRingHom.comp (Polynomial.mapRingHom i)) h₁ h₂ h₃ h₄ h₆
  change f W.b₂ = g (J.b₂.map i) at hb
  change f W.c₄ = g (J.c₄.map i) at hu
  change f W.c₆ = g (J.c₆.map i) at hv
  unfold g at hu hv
  rw [← hc₄,map_mul,Polynomial.aeval_C] at hu
  rw [← hc₆,map_mul,Polynomial.aeval_C] at hv
  simp only [map_mul,MvPolynomial.aeval_C]
  refine ⟨?_,?_,?_⟩
  · change f W.b₂ * PowerSeries.C (12:K)⁻¹ = _
    rw [hb,jetLongSeries,← jetSeries_aeval_map]
    <;> rfl
  · change f W.c₄ * algebraMap K (PowerSeries K) (12:K)⁻¹ = _
    rw [hu,mul_comm (algebraMap K (PowerSeries K) (12:K)),mul_assoc,← map_mul,
      mul_inv_cancel₀ (by norm_num : (12:K) ≠ 0),map_one,mul_one]
  · change f W.c₆ * algebraMap K (PowerSeries K) (216:K)⁻¹ = _
    rw [hv,mul_comm (algebraMap K (PowerSeries K) (216:K)),mul_assoc,← map_mul,
      mul_inv_cancel₀ (by norm_num : (216:K) ≠ 0),map_one,mul_one]

end Q484.CrystalFull
