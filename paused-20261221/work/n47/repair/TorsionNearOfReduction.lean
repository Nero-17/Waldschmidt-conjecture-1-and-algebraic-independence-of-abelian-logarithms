import Q484.AddBounds.Standard
import Q484.Main.UniformTranslation
import Q484.Corpet25.Model

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology

variable {I K : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    (L : Type) [NontriviallyNormedField L] [Algebra K L]
    (f : A.variety.left ⟶ space I K)
variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] [IsClosedImmersion f]

theorem torsion_near_of_corpetReduction (reduction : corpetReduction) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : A.pointsOver L in 𝓝 0, ∀ (P : A.pointsOver L) (n : ℕ),
      0 < n → n • P = 0 → inChart (P.toMul.left ≫ f) i →
      inChart ((P+Y).toMul.left ≫ f) i ∧
      ∀ z, Normalized ((P+Y).toMul.left ≫ f) z → c ≤ ‖z i‖ := by
  have := (local_norm p L).1
  exact torsion_near L f p (corpetModel_of_reduction reduction) dense M hf
    (Q484.AddBounds.translation_cross L f hf) i

end
end Q484.Main

