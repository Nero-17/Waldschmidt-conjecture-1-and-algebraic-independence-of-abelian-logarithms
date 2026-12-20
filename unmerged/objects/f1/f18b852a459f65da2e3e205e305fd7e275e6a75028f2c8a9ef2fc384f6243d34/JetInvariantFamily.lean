import Q484.CrystalFull.JetLinear
import Q484.CrystalFull.JetSubstitute
import Q484.CrystalFull.JetInvariantCurve
import Q484.CrystalFull.JetInvariantSolve

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ F : Type*} [Field F] [CharZero F] [Fintype σ]

set_option maxHeartbeats 1100000 in
theorem jetInvariantFamily (x y b c B : PowerSeries F)
    (curve : y^2 = 4*x^3-2*c*x-B) (v w : σ → PowerSeries F) :
    ∃ X Y b' : MvPowerSeries (Option σ) F,
      jetZeroRestriction X = x ∧ jetZeroRestriction Y = y ∧ jetZeroRestriction b' = b ∧
      Y^2 = 4*X^3-2*jetULift c*X-jetULift B ∧
      (∀ j, pderiv (some j) X = Y*jetULift (v j)) ∧
      (∀ j, pderiv (some j) Y = (6*X^2-jetULift c)*jetULift (v j)) ∧
      (∀ j, pderiv (some j) b' = X*jetULift (v j)+jetULift (w j)) := by
  let h := (jetSubstitute (jetLinear v) (jetLinear_constant v)).comp
    (PowerSeries.map (jetULift (σ := σ) (F := F)))
  have hz : h PowerSeries.X = jetLinear v := by
    simp [h]
  have hc (a : PowerSeries F) : h (PowerSeries.C a) = jetULift a := by
    simp [h]
  obtain ⟨X,Y,Z,cx,cy,cz,dx,dy,dz⟩ := jetInvariantSolve F x y b c
  have eq := jetInvariantCurve X Y c B dx dy (by rw [cx,cy]; exact curve)
  obtain ⟨x₀,xj⟩ := jetLinear_eval v h hz hc X
  obtain ⟨y₀,yj⟩ := jetLinear_eval v h hz hc Y
  obtain ⟨z₀,zj⟩ := jetLinear_eval v h hz hc Z
  refine ⟨h X,h Y,h Z + jetLinear w,x₀.trans cx,y₀.trans cy,?_,?_,?_,?_,?_⟩
  · rw [map_add,jetLinear_restrict,add_zero,z₀,cz]
  · simpa only [map_pow,map_sub,map_mul,map_ofNat,hc] using congrArg h eq
  · intro j
    rw [xj,dx]
  · intro j
    rw [yj,dy,map_sub,map_mul,map_pow,map_ofNat,hc]
  · intro j
    rw [map_add,zj,dz,jetLinear_partial]

end Q484.CrystalFull
