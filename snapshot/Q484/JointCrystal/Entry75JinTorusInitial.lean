import Q484.JointCrystal.Entry75JinTorus
import Q484.HeightFull.HValueCommonLaw
namespace Q484.HeightGrid
open Q484.HeightDisk Q484.Tensor MvPolynomial NormedSpace
variable {F L V : Type} [NormedField F] [CharZero F] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2500000

theorem entry75JinTorusInitial (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : F →+* L) (ρ s : F) (S : PowerSeries F) (x y b g₂ : F) (i j : V) (pt : V → L) (cut : ℕ)
    (hρ : ‖g ρ‖ = 1) (hs : UnitBound ((p:ℝ)^3) (scalarSeries (PowerSeries.map g S)))
    (hx : ∀ m, ‖initialX (g x) (g y) (g b) (g g₂) m‖ ≤ ((p:ℝ)^3)^(m+1))
    (hb : ‖g b‖ ≤ (p:ℝ)^3)
    (hq : ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹) (hg : ‖g s * pt j‖ ≤ ((p:ℝ)^2)⁻¹)
    (Y : F) (he : g Y = g ρ * exp (g s * pt j) *
      hValue (initialH (PowerSeries.map g S) (g x) (g y) (g b) (g g₂)) (pt i))
    (sign : Bool) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1)) (g (if sign then Y else Y⁻¹))
      (eval pt (MvPolynomial.map g (jinTorusPoly ρ s (initialH S x y b g₂) i j cut sign))) := by
  refine entry75JinTorus p g ρ s _ i j pt cut hρ ?_ hq hg Y ?_ sign
  · rw [initialH_map]
    exact kernel_unit p _ _ _ hx hb hs
  · rw [initialH_map]
    exact he

#print axioms entry75JinTorusInitial
end Q484.HeightGrid
