import Q484.HeightFull.ChosenTowerCoord
import Q484.HeightComplex.MarkedChartAdd
import Q484.HeightFull.ChosenTowerCoordSlope
import Q484.HeightFull.ChosenTowerCoordRigid
import Q484.HeightComplex.PointManyGrid
namespace Q484.Katz
open Q484.HeightFull Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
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
    {N : ℕ} [NeZero N] (τ : F →ₐ[L] ℂ)

variable (k : Fin E.degree)

variable {K R : Type} [Field K] [DecidableEq K] [CharZero K] [Field R] [DecidableEq R]
theorem entry77GridSlope (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (σ : F →+* K) (D : WeierstrassCurve R) (U : WeierstrassCurve K)
    (f : killedBy N U.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (π : killedBy N (E.ambientPoints F) ≃+ killedBy N D.toAffine.Point)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (b : D.toAffine.Point → K) (law : JetModelSlopeLaw D U f b)
    (xy : ∀ P, P ≠ 0 →
      let x := affineCoords U.toAffine (jetLabelPoint f (π P).val) false
      let y := affineCoords U.toAffine (jetLabelPoint f (π P).val) true
      σ (chosenTowerCoord E e s c k P 1) = x + U.b₂/12 ∧
      σ (chosenTowerCoord E e s c k P 2) = 2*y+U.a₁*x+U.a₃)
    {I : Type} {J : I → Type} {d : ℕ} {v : Values (F:=F) J}
    {M : FrameForms J d} {C : I → EllipticChart J} {p : Fin d → ℂ}
    (grid : GridManyValues τ.toRingHom v M C p) (i : I) (hz : (C i).ζ = data.ζ)
    (P : killedBy N (E.ambientPoints F)) (hp : P ≠ 0)
    (he : data.expV (M.z i p,M.t i p) = chosenTowerIncl E τ N P) :
    σ (v.B i) = b (π P).val := by
  let coord := fun Q : killedBy N (E.ambientPoints F) =>
    if Q = 0 then (0 : Fin 3 → K) else fun j => σ (chosenTowerCoord E e s c k Q j)
  have eq := chosenTowerCoordRigid D U f π coord card b law (by simp [coord])
    (by intro Q hQ; simpa only [coord,if_neg hQ] using xy Q hQ)
    (by
      intro Q T hQ hT hQT
      simp only [coord,if_neg hQ,if_neg hT,if_neg hQT]
      intro ne
      have h := chosenTowerCoordSlope E e s c g₂ data τ k deg hc hs Q T hQ hT hQT
        (fun h => ne (congrArg σ h))
      simpa only [map_add,map_sub,map_mul,map_div₀,map_ofNat] using congrArg σ h) P
  have nt : (π P).val ≠ 0 := fun h =>
    hp (π.injective ((Subtype.ext h : π P = 0).trans (map_zero π).symm))
  have first : v.B i = chosenTowerCoord E e s c k P 0 := by
    apply τ.injective
    have h : τ.toRingHom (v.B i) = M.t i p - (C i).ζ (M.z i p) := grid.second i
    rw [h,hz]
    exact ((chosenTowerCoord_spec E e s c g₂ data τ k deg hc hs P _ _ hp he).2 0).symm
  rw [first]
  simp only [coord,if_neg hp,psiManyCoord,if_neg nt] at eq
  exact congrFun eq 0
#print axioms entry77GridSlope
end
end Q484.Katz

