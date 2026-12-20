import Q484.HeightFull.ActionPolarFamily
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K F] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
open Q484.Height.IntegralTorus
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K F))

open Q484.Height Q484.Height.MarkedUnit Filter Topology






open Q484.AddGraph Q484.Main Q484.Curve WeierstrassCurve.Projective

open Q484.Height.MarkedProjection

local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))


open Q484.JointCrystal
theorem actionPolarLabels [CharZero K] {I A : Type} [LinearOrder I] [AddCommGroup A]
    (P : ∀ i, {j : I // i ≤ j} → BK)
    (T : ∀ i, {j : I // i ≤ j} → Over (Spec (.of K))) [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (π : ∀ i j, T i j ⟶ C.variety) [∀ i j, IsMonHom (π i j)]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K)
    [IsClosedImmersion e] (g₂ g₃ : K)
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)


    (φ₀ : C.points →+ A) (points : I → A) (ind : LinearIndependent ℤ points)
    (labels : ∀ i j, φ₀ (P i j) = points j.val)
    (D : ∀ i j, ActionPolarSource (π i j) e (-g₃/4) (P i j)) :
    ∃ models : ∀ i j, ActionMilneModel (π i j) e (restrictPoints C.variety (fieldPointArrow K ℂ) (P i j)),
      ∀ i j, (models i j).inc = (D i j).inc ∧ (models i j).Uₐ = actionPolarU C (P i j) := by
  have hn (i : I) (j : {j : I // i ≤ j}) :
      restrictPoints C.variety (fieldPointArrow K ℂ) (P i j) ≠ 0 := by
    intro h
    have hp : P i j = 0 := fieldPoints_injective K ℂ C.variety (h.trans (map_zero (restrictPoints C.variety (fieldPointArrow K ℂ))).symm)
    exact ind.ne_zero j.val ((labels i j).symm.trans ((congrArg φ₀ hp).trans (map_zero φ₀)))
  obtain ⟨m,hm⟩ := actionPolarFamily P T π e g₂ g₃ u rep hn D
  exact ⟨m,fun i j => ⟨(hm i j).1,(hm i j).2.1⟩⟩

#print axioms actionPolarLabels
end Q484.HeightFull
