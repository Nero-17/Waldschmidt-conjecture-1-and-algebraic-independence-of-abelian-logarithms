import Q484.HeightFull.ChosenTowerCoord
import Q484.HeightComplex.MarkedChartAdd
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
include data σ in
theorem chosenTowerCoordSlope (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (P Q : killedBy N (E.ambientPoints F)) (hp : P ≠ 0) (hq : Q ≠ 0) (hsum : P+Q ≠ 0) :
    let coord := chosenTowerCoord (N:=N) (F:=F) E e s c k
    coord P 1 ≠ coord Q 1 →
    coord P 0 + coord Q 0 - coord (P+Q) 0 =
      (coord P 2 - coord Q 2) / (2 * (coord P 1 - coord Q 1)) := by
  intro coord hx
  obtain ⟨⟨z,t⟩,hz⟩ := data.lift (chosenTowerIncl E σ N P)
  obtain ⟨⟨u,v⟩,hu⟩ := data.lift (chosenTowerIncl E σ N Q)
  have hz' := chosenTowerCoord_spec E e s c g₂ data σ k deg hc hs P z t hp hz
  have hu' := chosenTowerCoord_spec E e s c g₂ data σ k deg hc hs Q u v hq hu
  have he : data.expV (z+u,t+v) = chosenTowerIncl E σ N (P+Q) := by
    change data.expV ((z,t)+(u,v)) = _
    rw [map_add,hz,hu,map_add]
  have ha := chosenTowerCoord_spec E e s c g₂ data σ k deg hc hs (P+Q) _ _ hsum he
  have hd : data.X z - data.X u ≠ 0 := by
    apply sub_ne_zero.mpr
    change ![t-data.ζ z,data.X z,data.Y z] (1 : Fin 3) ≠ ![v-data.ζ u,data.X u,data.Y u] (1 : Fin 3)
    rw [← hz'.2 1,← hu'.2 1]
    exact σ.injective.ne hx
  apply σ.injective
  change σ (coord P 0 + coord Q 0 - coord (P+Q) 0) = σ ((coord P 2 - coord Q 2) / (2 * (coord P 1 - coord Q 1)))
  dsimp only [coord]
  rw [map_sub,map_add,map_div₀,map_sub,map_mul,map_ofNat,map_sub,
    hz'.2 0,hu'.2 0,ha.2 0,hz'.2 2,hu'.2 2,hz'.2 1,hu'.2 1]
  change (t-data.ζ z) + (v-data.ζ u) - (t+v-data.ζ (z+u)) =
    (data.Y z-data.Y u)/(2*(data.X z-data.X u))
  linear_combination data.chartAdd z u hu'.1 hz'.1 ha.1 hd
#print axioms chosenTowerCoordSlope
end
end Q484.HeightFull
