import Q484.HeightFull.RankArchGeneratedBase
import Q484.HeightFull.MarkedOrbitLift
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)

variable (k : Fin E.degree) (σ : F →ₐ[L] ℂ)

theorem chosenTowerBetaUnique (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (Y Z : E.ambientPoints F) (P : A.pointsOver F)
    (hy : E.project _ Y = P) (hz : E.project _ Z = P)
    (hp : P.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2)
    (hb : rankArchTorusSectionBeta E e s c k Y = rankArchTorusSectionBeta E e s c k Z) :
    Y = Z := by
  unfold rankArchTorusSectionBeta at hb
  rw [hy,hz] at hb
  dsimp only at hb
  rw [dif_pos hp,dif_pos hp] at hb
  let x := sectionValueAt E e s 2 P hp
  have he : vectorAt E Y x = vectorAt E Z x := by
    funext j
    have hj : j = k := Fin.ext (by have h1 := j.isLt; have h2 := k.isLt; omega)
    rw [hj]
    exact (div_left_inj' ((map_ne_zero_iff _ (algebraMap L F).injective).mpr hc)).mp hb
  have hx : E.project _ x = P := sectionValueAt_project E e s hs 2 P hp
  have eq := congrArg (E.ambientKernel F) he
  rw [vectorAt_spec E _ _ (hy.trans hx.symm),vectorAt_spec E _ _ (hz.trans hx.symm)] at eq
  exact sub_left_inj.mp eq

include e in
theorem chosenTowerLiftUnique [CharZero F] {N : ℕ} [NeZero N]
    (Y Z : E.ambientPoints F) (hp : E.project _ Y = E.project _ Z)
    (hn : N • Y = N • Z) : Y = Z := by
  let t : killedBy N (E.ambientPoints F) := ⟨Y-Z,show N • (Y-Z) = 0 by rw [smul_sub,hn,sub_self]⟩
  have ht : t = 0 := by
    apply (markedTorsionBijective E e F N (NeZero.pos N)).injective
    apply Subtype.ext
    change E.project _ (Y-Z) = E.project _ 0
    rw [map_sub,hp,sub_self,map_zero]
  exact sub_eq_zero.mp (congrArg Subtype.val ht)

#print axioms chosenTowerBetaUnique
#print axioms chosenTowerLiftUnique
end
end Q484.HeightFull

