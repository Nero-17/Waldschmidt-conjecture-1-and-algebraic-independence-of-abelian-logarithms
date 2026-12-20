import Q484.HeightFull.VectorDiskExtract
import Q484.HeightFull.LongDivisionLabel
namespace Q484.HeightDisk
open PowerSeries WeierstrassCurve.Affine
open scoped Classical
variable {K I : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
  {F : Type} [NormedField F] [DecidableEq F]
set_option maxHeartbeats 2000000

theorem vectorDiskMap (p : ℕ) (E : WeierstrassCurve F) (g : F →+* K)
    (iso : Isometry g) (Z : I → E.toAffine.Point) (b : I → F)
    (hz : ∀ i, (Z i = 0 ∧ ‖b i‖ ≤ ((p:ℝ)^6)⁻¹) ∨
      ∃ (x y : F) (h : E.toAffine.Nonsingular x y),
        Z i = .some x y h ∧ (p:ℝ)^20 ≤ ‖x‖ ∧ ‖b i - y/x - E.a₁/2‖ ≤ ((p:ℝ)^6)⁻¹) :
    ∀ i, (jetPointMap E g (Z i) = 0 ∧ ‖g (b i)‖ ≤ ((p:ℝ)^6)⁻¹) ∨
      ∃ (x y : K) (h : (E.map g).toAffine.Nonsingular x y),
        jetPointMap E g (Z i) = .some x y h ∧ (p:ℝ)^20 ≤ ‖x‖ ∧ ‖g (b i) - y/x - (E.map g).a₁/2‖ ≤ ((p:ℝ)^6)⁻¹ := by
  have norm (a : F) : ‖g a‖ = ‖a‖ := by simpa only [map_zero,dist_zero_right] using iso.dist_eq a 0
  intro i
  rcases hz i with ⟨zero,hb⟩|⟨x,y,h,ez,hx,hb⟩
  · left
    rw [zero,map_zero,norm]
    exact ⟨rfl,hb⟩
  · right
    refine ⟨g x,g y, (E.toAffine.map_nonsingular g.injective x y).mpr h,?_,?_,?_⟩
    · rw [ez]; rfl
    · rwa [norm]
    · change ‖g (b i) - g y/g x - g E.a₁/2‖ ≤ _
      simpa only [map_sub,map_div₀,map_ofNat] using
        (norm (b i - y/x - E.a₁/2)).le.trans hb
#print axioms vectorDiskMap
end Q484.HeightDisk
