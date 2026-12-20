import Q484.Main.ReceivingTranslation
import Q484.Main.ExponentialDisk

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology

variable {I K L : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    [NontriviallyNormedField L] [Algebra K L] (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] {d : ℕ}
open Q484.Division Q484.Readout
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra Ω L] [IsScalarTower K Ω L]
theorem jkDomainReceivingDisk (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (hf : f ≫ projection I K = A.variety.hom)
    (cross : translationCross L f) (i : I)
    (exp : (Fin d → L) → E.ambientPoints L)
    {B : Type} [NormedAddCommGroup B] [NormedSpace L B]
    (u : (Fin d → L) → B) (decode : B → E.ambientPoints L)
    (hu : AnalyticAt L u 0) (hd : ContinuousAt decode (u 0))
    (ρ : ℝ) (hρ : 0 < ρ)
    (local_eq : ∀ z, ‖z‖ < ρ → exp z = decode (u z))
    {N : ℕ} (v : Fin d → L)
    (hs : ∀ j : ℕ, exp (((j : L) / (N : L)) • v) = j • exp ((N : L)⁻¹ • v)) :
    exp 0 = 0 ∧ ContinuousAt exp 0 ∧
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ r < ρ ∧
      ∀ z : Fin d → L, ‖z‖ ≤ r → ∀ (X : E.ambientPoints L) (m : ℕ), 0 < m →
      m • X = 0 → inChart ((projectAmbient E L X).toMul.left ≫ f) i →
      inChart ((projectAmbient E L (X + exp z)).toMul.left ≫ f) i ∧
      ∀ a, Normalized ((projectAmbient E L (X + exp z)).toMul.left ≫ f) a → c ≤ ‖a i‖ := by
  have h0 : exp 0 = 0 := by simpa using hs 0
  have he : ContinuousAt exp 0 := by
    apply (hd.comp hu.continuousAt).congr
    filter_upwards [Metric.ball_mem_nhds (0 : Fin d → L) hρ] with z hz
    exact (local_eq z (by simpa [Metric.mem_ball, dist_zero_right] using hz)).symm
  obtain ⟨c,r,hc,hr,disk⟩ := exp_disk E f p cor dense M hf cross i exp he h0
  refine ⟨h0,he,c,min r (ρ / 2),hc,lt_min hr (half_pos hρ),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ),?_⟩
  intro z hz X m hm ht hchart
  exact disk z (hz.trans (min_le_left _ _)) X m hm ht hchart

end
end Q484.Main
