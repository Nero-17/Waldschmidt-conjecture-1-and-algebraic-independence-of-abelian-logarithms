import Q484.HeightFull.RankStopActualChart
import Q484.HeightFull.ChosenTowerLabel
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

variable (k : Fin E.degree)
open Q484.Quant
variable {I : Type} {J : I → Type} [∀ i, IsEmpty (J i)]

theorem rank83TowerEmbedding [NumberField F] [IsScalarTower ℚ L F]
    (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hp : ∀ v : ℤ × ℤ, Ω (v.1,v.2) = (data.Λ v,data.quasi v))
    (Wbase : WeierstrassCurve ℚ) (hg₂ : algebraMap ℚ L (Wbase.c₄/12) = g₂)
    (β₀ : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N) :
    let curve := chosenTowerChart (J:=J) E e s c g₂ data hζ
    let coord := chosenTowerCoord (N:=N) (F:=F) E e s c k
    let β := chosenTowerLabel E e β₀
    (∀ v, E.project _ (β.symm v).val.val = (β₀.symm v).val) ∧
    (∀ z, curve.S z = 0 → deriv curve.S z ≠ 0) ∧
    (∀ z, curve.S z = 0 → ∃ j, z = FW.period data.periods j) ∧
    ∀ (ρ : F →ₐ[ℚ] ℂ) (_ : ∀ x : L, ρ (algebraMap L F x) = algebraMap L ℂ x),
      ∃ (β' : killedBy N (killedBy N (E.ambientPoints F)) ≃+ ZMod N × ZMod N)
        (incl : killedBy N (E.ambientPoints F) →+ E.ambientPoints ℂ),
        (∀ v : ℤ × ℤ, incl (β'.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
          data.expV (Ω ((v.1:ℂ)/N,(v.2:ℂ)/N))) ∧
        ρ (algebraMap ℚ F (Wbase.c₄/12)) = curve.g₂ ∧
        (∀ v z t, v ≠ 0 → data.expV (z,t) = incl v →
          curve.S z ≠ 0 ∧ ∀ j : Fin 3, ρ (coord v j) = ![t - curve.ζ z, curve.X z, curve.Y z] j) := by
  intro curve coord β
  have valid := rankStopActualChart (J:=J) data hζ
  refine ⟨chosenTowerLabel_spec E e β₀,valid.1,valid.2,?_⟩
  intro ρ hρ
  let ψ : F →ₐ[L] ℂ := { ρ.toRingHom with commutes' := hρ }
  obtain ⟨β',period⟩ := chosenTowerBasis β Ω data.expV (chosenTowerIncl E ψ N)
    (chosenTowerIncl_inj E ψ N) data.lift (chosenTowerKernel E e s c g₂ data Ω hp)
  refine ⟨β',chosenTowerIncl E ψ N,period,?_,chosenTowerCoord_spec E e s c g₂ data ψ k deg hc hs⟩
  change ρ (algebraMap ℚ F (Wbase.c₄/12)) = algebraMap L ℂ g₂
  rw [IsScalarTower.algebraMap_apply ℚ L F,hg₂,hρ]
#print axioms rank83TowerEmbedding
end
end Q484.HeightFull