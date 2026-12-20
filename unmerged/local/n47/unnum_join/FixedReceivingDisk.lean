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
theorem fixedReceivingDisk (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (hf : f ≫ projection I K = A.variety.hom)
    (cross : translationCross L f) (i : I)
    (exp : (Fin d → L) → E.ambientPoints L) (he : ContinuousAt exp 0) (h0 : exp 0 = 0) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ {N : ℕ}
    (hM : A.MilneFiniteFlat) (hN : 0 < N)
    (P : E.points) (v : Fin d → L)
    (hz : N • exp ((N : L)⁻¹ • v) = restrictPoints E.total (fieldPointArrow K L) P)
    (hs : ∀ j : ℕ, exp (((j : L) / (N : L)) • v) = j • exp ((N : L)⁻¹ • v))
    (D : IntermediateField K Ω) (Q₀ : fieldRows E.total Ω) (hd : D = levelField N Q₀)
    (Q : fieldRows E.total D)
    (label : (Fin d → ZMod N) →+ fieldRows E.total D)
    (hQ : N • towerPoints K D Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) P)
    (hi : Function.Injective label)
    (ho : ∀ a : fieldRows E.total D, N • a = 0 → ∃ x, label x = a)
    (σ : D →ₐ[K] L),
    ∀ (j : ℕ) (Y : E.ambientPoints L),
      N • Y = j • restrictPoints E.total (fieldPointArrow K L) P →
      ‖((j : L) / (N : L)) • v‖ ≤ r →
      ∃! x, Y = receivingPoints E σ (label x) + exp (((j : L) / (N : L)) • v) ∧
        (inChart ((projectAmbient E L (receivingPoints E σ (label x))).toMul.left ≫ f) i →
          inChart ((projectAmbient E L Y).toMul.left ≫ f) i ∧
          ∀ z, Normalized ((projectAmbient E L Y).toMul.left ≫ f) z → c ≤ ‖z i‖) := by
  obtain ⟨c,r,hc,hr,disk⟩ := exp_disk E f p cor dense M hf cross i exp he h0
  refine ⟨c,r,hc,hr,?_⟩
  intro N hM hN P v hz hs D Q₀ hd Q label hQ hi ho σ j Y hY hv
  obtain ⟨_,_,_,rows⟩ := receiving_translation E hM hN P v exp hz hs D Q₀ hd Q label hQ hi ho σ
  obtain ⟨x,hx,uniq⟩ := rows j Y hY
  refine ⟨x,⟨hx,?_⟩,fun y hy => uniq y hy.1⟩
  intro hchart
  have ht : N • receivingPoints E σ (label x) = 0 := by
    rw [← map_nsmul, ← map_nsmul, show N • x = 0 by
      funext k
      simp [Pi.smul_apply, nsmul_eq_mul], map_zero, map_zero]
  rw [hx]
  exact disk _ hv _ N hN ht hchart

end
end Q484.Main
