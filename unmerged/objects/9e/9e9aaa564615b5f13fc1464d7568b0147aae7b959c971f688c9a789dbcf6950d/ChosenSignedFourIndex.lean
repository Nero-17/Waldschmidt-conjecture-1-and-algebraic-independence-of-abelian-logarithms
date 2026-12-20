import Q484.NodeVary.StoppingRelabel
import Q484.CompareFull.Four

namespace Q484.HeightGrid
open Q484.CompareFull Q484.NodeVary Q484.Stopping Q484.MovingCompare Q484.Tensor
open Q484.Tensor Q484.Stopping Q484.Upper Q484.MovingCompare Module
open scoped Classical

theorem chosen_signed_four_index {k d N D w m : ℕ}
    {S : AddSubgroup ((Fin k → Fin d) → ZMod N)}
    (hi : ∀ (γ : CoordinateAut (Fin k → Fin d) N)
      (U : Submodule ℚ ((Fin k → Fin d) → ℚ)), Module.finrank ℚ U < w →
      D ≤ (S.map γ.toAddEquiv.toAddMonoidHom ⊔
        (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index)
    (U : Submodule ℚ ((Fin k → Fin d) → ℚ)) (hu : Module.finrank ℚ U < w)
    {b : ℝ} {y : (Fin k → Fin d) → ℂ}
    {r : ℕ} (hr : 0 < r) (v : Module.Basis (Fin r) ℤ (lattice U))
    (hv : ∀ j, ‖(v j).val‖ ≤ b)
    (hclose : Metric.infDist (WithLp.toLp 2 y)
      (complexSpace U : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤ (2:ℝ)^(-((m:ℝ)^4))) :
    ∀ g₀ : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
      Four (relabelGroup g₀ S) (D:ℝ) b m y := by
  intro g₀
  exact ⟨U,r,hr,v,hv,Nat.cast_le.mpr (stopping_relabel_index hi g₀ U hu),hclose⟩

#print axioms chosen_signed_four_index
end Q484.HeightGrid
