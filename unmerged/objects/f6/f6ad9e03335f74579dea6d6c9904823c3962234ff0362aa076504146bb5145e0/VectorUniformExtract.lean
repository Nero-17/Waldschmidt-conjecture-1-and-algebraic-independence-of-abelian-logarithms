import Q484.HeightFull.LongUniformShrink
import Q484.HeightFull.VectorDiskCoordinateReverse
namespace Q484.HeightDisk
open scoped Classical
open PowerSeries
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2000000
open Filter
theorem vectorUniformExtract {I G : Type} [Finite I] [AddCommGroup G]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (π : G →+ E.toAffine.Point) (b : G → K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (longAffineSlope E (π a) (π d) + E.a₁/2))
    (axis : ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → b (a+d) = b a + b d)
    (P : I → G) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i, (π (n₀ • P i) = 0 ∧ ‖b (n₀ • P i)‖ ≤ ((p:ℝ)^6)⁻¹) ∨
      ∃ (x y : K) (h : E.toAffine.Nonsingular x y),
        π (n₀ • P i) = .some x y h ∧ (p:ℝ)^20 ≤ ‖x‖ ∧
          ‖b (n₀ • P i) - y/x - E.a₁/2‖ ≤ ((p:ℝ)^6)⁻¹ := by
  obtain ⟨W,T,hw,hflow,H,e,he,n₀,pos,u,h⟩ := longUniformShrink p E h1 h2 h3 h4 h6 π b law axis P
  refine ⟨n₀,pos,?_⟩
  intro i
  obtain ⟨proj,deep,small⟩ := h i
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hb := small.le.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 (by decide : 6 ≤ 10)))
  rw [he] at proj
  by_cases hn : (u i).val = 0
  · rw [hn,zetaZero E W T hw hflow,add_zero] at hb
    rw [hn,longGroupPoint_zero] at proj
    exact .inl ⟨proj,hb⟩
  obtain ⟨hx,hc⟩ := vectorDiskCoordinateReverse p E W T h1 h2 h3 h4 h6 hw hflow
    (u i).val hn deep.le _ hb
  have nonzero : (e (u i)).val ≠ 0 := by
    intro eq
    have z : u i = 0 := e.injective (by rw [map_zero]; exact Subtype.ext eq)
    exact hn (congrArg Subtype.val z)
  rw [he] at nonzero
  unfold longGroupPoint at proj nonzero
  split at proj
  · exact .inr ⟨_,_,_,proj,hx,hc⟩
  · rename_i hh
    exact (nonzero (dif_neg hh)).elim
#print axioms vectorUniformExtract
end Q484.HeightDisk
