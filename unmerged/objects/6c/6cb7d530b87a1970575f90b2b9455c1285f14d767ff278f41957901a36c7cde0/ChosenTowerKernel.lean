import Q484.HeightFull.ChosenTowerOrientation
import Q484.HeightFull.MarkedArchExpProject
import Q484.HeightFull.VectorOrbitPoint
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
    {N : ℕ} [NeZero N] (σ : F →ₐ[L] ℂ)

def chosenTowerIncl (N : ℕ) : killedBy N (E.ambientPoints F) →+ E.ambientPoints ℂ :=
  (restrictPoints E.total (changeArrow σ)).comp (killedBy N (E.ambientPoints F)).subtype

theorem chosenTowerIncl_inj (N : ℕ) : Function.Injective (chosenTowerIncl E σ N) := by
  letI : Algebra F ℂ := σ.toRingHom.toAlgebra
  have : Epi (changeArrow σ).left := fieldSpecMap_epi F ℂ
  exact (restrictPoints_injective E.total (changeArrow σ)).comp Subtype.val_injective

theorem chosenTowerKernel (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hp : ∀ v : ℤ × ℤ, Ω (v.1,v.2) = (data.Λ v,data.quasi v)) :
    ∀ x, data.expV x = 0 ↔ ∃ a : ℤ × ℤ, Ω (a.1,a.2) = x := by
  rintro ⟨z,t⟩
  constructor
  · intro h
    obtain ⟨v,hv⟩ := (data.exactness z).mp (data.proj _ _ h)
    refine ⟨v,?_⟩
    rw [hp]
    have hz := data.periodV v
    rw [hv] at hz
    have ht : data.quasi v - t = 0 := data.vertical _ (by
      rw [show ((0:ℂ),data.quasi v - t) = (z,data.quasi v) - (z,t) by simp, map_sub,hz,h,sub_zero])
    exact Prod.ext hv (sub_eq_zero.mp ht)
  · rintro ⟨v,hv⟩
    rw [← hv,hp]
    exact data.periodV v

theorem chosenTowerNonzero (v : killedBy N (E.ambientPoints F)) (hv : v ≠ 0)
    (z t : ℂ) (he : data.expV (z,t) = chosenTowerIncl E σ N v) : data.projC z ≠ 0 := by
  intro hz
  obtain ⟨a,ha⟩ := (data.exactness z).mp hz
  have hp := data.periodV a
  rw [ha] at hp
  have hw : data.expV (0,t-data.quasi a) = chosenTowerIncl E σ N v := by
    rw [show ((0:ℂ),t-data.quasi a) = (z,t) - (z,data.quasi a) by simp,map_sub,hp,sub_zero,he]
  have ht : N • v = 0 := Subtype.ext v.property
  have hh : N • (t-data.quasi a) = 0 := data.vertical _ (by
    rw [show ((0:ℂ),N • (t-data.quasi a)) = N • ((0:ℂ),t-data.quasi a) by simp,
      map_nsmul,hw,← map_nsmul,ht,map_zero])
  rw [nsmul_eq_mul] at hh
  have h0 := (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [h0,show ((0:ℂ),(0:ℂ)) = (0:ℂ × ℂ) from rfl,map_zero] at hw
  exact hv (chosenTowerIncl_inj E σ N (hw.symm.trans (map_zero _).symm))
#print axioms chosenTowerNonzero
#print axioms chosenTowerKernel
end
end Q484.HeightFull
