import Q484.HeightFull.VectorDiskMap
import Q484.HeightFull.VectorUniformExtract
namespace Q484.HeightDisk
open scoped Classical
open PowerSeries
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 2000000
open Filter
theorem vectorUniformMap {I G : Type} [Finite I] [AddCommGroup G]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (π : G →+ E.toAffine.Point) (b : G → K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (longAffineSlope E (π a) (π d) + E.a₁/2))
    (axis : ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → b (a+d) = b a + b d)
    (P : I → G) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {L : Type} [NontriviallyNormedField L] [CharZero L]
      [IsUltrametricDist L] [CompleteSpace L] (g : K →+* L), Isometry g → ∀ i,
      (jetPointMap E g (π (n₀ • P i)) = 0 ∧ ‖g (b (n₀ • P i))‖ ≤ ((p:ℝ)^6)⁻¹) ∨
      ∃ (x y : L) (h : (E.map g).toAffine.Nonsingular x y),
        jetPointMap E g (π (n₀ • P i)) = .some x y h ∧ (p:ℝ)^20 ≤ ‖x‖ ∧
          ‖g (b (n₀ • P i)) - y/x - (E.map g).a₁/2‖ ≤ ((p:ℝ)^6)⁻¹ := by
  obtain ⟨n₀,pos,hz⟩ := vectorUniformExtract p E h1 h2 h3 h4 h6 π b law axis P
  refine ⟨n₀,pos,?_⟩
  intro L _ _ _ _ g iso
  exact vectorDiskMap p E g iso (fun i => π (n₀ • P i)) (fun i => b (n₀ • P i)) hz
#print axioms vectorUniformMap
end Q484.HeightDisk
