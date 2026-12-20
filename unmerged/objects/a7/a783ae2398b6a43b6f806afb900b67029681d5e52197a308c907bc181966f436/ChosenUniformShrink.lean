import Q484.HeightFull.ChosenKernelBase
import Q484.HeightFull.LongFiniteIndex
import Q484.HeightFull.LongDiskShrink
namespace Q484.HeightDisk
open scoped Classical
open PowerSeries
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2000000
open Filter
theorem chosenUniformShrink {I G : Type} [Finite I] [AddCommGroup G]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (π : G →+ E.toAffine.Point) (b : G → K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (longAffineSlope E (π a) (π d) + E.a₁/2))
    (axis : ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → b (a+d) = b a + b d)
    (P : I → G) {F : Type} [Field F] [NumberField F] (g₂ : F) :
    ∃ b₀ : ℕ, 0 < b₀ ∧
      (∀ {E L : Type} [Field E] [CharZero E] [NormedField L] [CharZero L] [IsUltrametricDist L]
        [NormedAlgebra ℚ_[p] L] (ι : F →+* E) (σ : E →+* L) (i : ℕ) (m : Fin 3 →₀ ℕ),
      ‖σ ((Q484.Signed.Direct.psiHKernel (ι g₂) i).coeff m)‖ ≤ ((p:ℝ)^(b₀+1))^(i+1)) ∧
    ∃ W T : PowerSeries K, LongWEquation E W ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
      ∃ H : AddSubgroup E.toAffine.Point, ∃ e : parameterDisk p K ≃+ H,
      (∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val) ∧
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ u : I → parameterDisk p K, ∀ i,
        π (n₀ • P i) = (e (u i)).val ∧
        ‖(u i).val‖ < ((p:ℝ)^(b₀+15))⁻¹ ∧
        ‖b (n₀ • P i) + longL E W T (u i).val‖ < ((p:ℝ)^(b₀+15))⁻¹ := by
  obtain ⟨b₀,hb,_,_,hc⟩ := Q484.Signed.Direct.chosenKernelBase g₂ p
  refine ⟨b₀,hb,@hc,?_⟩
  obtain ⟨_,_,_,_,H,_,_,hm⟩ := longGroupEquiv p E h1 h2 h3 h4 h6
  obtain ⟨m,hpos,hall⟩ := Q484.Height.longUniformMultiple p E H hm
  obtain ⟨W,T,hw,hflow,H',e,he,u,_,hs⟩ := longDiskShrink p E h1 h2 h3 h4 h6 π b law axis
    (fun i => m • P i) (fun i => (hm _).mp (by rw [map_nsmul]; exact hall _))
  have hp0 := hp.out.pos
  have hsmall : 0 < ((p:ℝ)^(b₀+15))⁻¹ := by positivity
  obtain ⟨k,hk,_⟩ := (hs _ (half_pos hsmall)).exists
  refine ⟨W,T,hw,hflow,H',e,he,p^k*m,by positivity,fun i => (p^k : ℕ) • u i,?_⟩
  intro i
  rw [mul_smul]
  exact ⟨(hk i).1,((hk i).2.1.trans (min_le_left _ _)).trans_lt (half_lt_self hsmall),
    ((hk i).2.2.trans (min_le_left _ _)).trans_lt (half_lt_self hsmall)⟩
#print axioms chosenUniformShrink
end Q484.HeightDisk

