import Q484.HeightFull.ActualOriginCoordinatePivot
import Q484.HeightFull.ActionPolarParam
import Q484.HeightFull.VectorOpenRatio
import Q484.HeightFull.VectorOriginDomain

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.Local
open Q484.AddSection
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem actualOriginBasic {X : Scheme.{0}} (x z a b : Γ(X,⊤))
    (cubic : z = x^3 + a*x*z^2 + b*z^3) (unit : IsUnit (1-b*z^2)) :
    X.basicOpen (-x) = X.basicOpen (-z) := by
  have neg (u : Γ(X,⊤)) : X.basicOpen (-u) = X.basicOpen u := by
    have h := congrArg (fun y : Γ(X,⊤) => X.basicOpen y) (neg_mul_neg u u)
    simpa only [Scheme.basicOpen_mul,inf_idem] using h
  rw [neg,neg]
  obtain ⟨k,hk⟩ := unit.exists_right_inv
  have h : z * (1-b*z^2) = x * (x^2 + a*z^2) := by linear_combination cubic
  have hz : z = x * ((x^2 + a*z^2)*k) := by
    rw [← mul_assoc,← h,mul_assoc,hk,mul_one]
  have hx : x^3 = z * (1-a*x*z-b*z^2) := by linear_combination -cubic
  apply le_antisymm
  · have e : X.basicOpen x = X.basicOpen (x^3) := by
      rw [pow_succ,pow_two,Scheme.basicOpen_mul,Scheme.basicOpen_mul,inf_idem,inf_idem]
    rw [e,hx,Scheme.basicOpen_mul]
    exact inf_le_left
  · rw [hz,Scheme.basicOpen_mul]
    exact inf_le_left

theorem actualOriginCoordinateOpen {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (cubic : vectorOpenPivotRatio e 2 = (vectorOpenPivotRatio e 0)^3 +
      algebraMap K _ a * vectorOpenPivotRatio e 0 * (vectorOpenPivotRatio e 2)^2 +
      algebraMap K _ b * (vectorOpenPivotRatio e 2)^3) :
    IsAffineOpen (actionPolarOpen e b) ∧
      (actionPolarOpen e b).toScheme.basicOpen (actionPolarParam e b) =
        (actionPolarOpen e b).ι ⁻¹ᵁ (e ⁻¹ᵁ U K 2) := by
  let O := e ⁻¹ᵁ U K 1
  let V := actionPolarOpen e b
  let f := (vectorOpenLE A (actionPolarLe e b)).left
  refine ⟨(vectorOriginDomain O ((affine_U K 1).preimage e) (actionPolarDen e b)).1,?_⟩
  have eq := congrArg f.appTop cubic
  simp only [map_add,map_mul,map_pow] at eq
  have unit := actionPolarUnit e b
  rw [actionPolarDen,map_sub,map_one,map_mul,neg_sq,map_pow] at unit
  have h := actualOriginBasic (X:=V.toScheme) _ _ _ _ eq unit
  have hf : f ≫ O.ι = V.ι := Scheme.homOfLE_ι _ (actionPolarLe e b)
  have ratio : O.ι ⁻¹ᵁ (e ⁻¹ᵁ U K 2) = O.toScheme.basicOpen (-vectorOpenPivotRatio e 2) := by
    rw [actualOriginRatioEq]
    exact vectorOpenRatio e 1 2
  change V.toScheme.basicOpen (f.appTop (-vectorOpenPivotRatio e 0)) = V.ι ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
  rw [map_neg,h]
  have hn : f.appTop (-vectorOpenPivotRatio e 2) = -f.appTop (vectorOpenPivotRatio e 2) :=
    map_neg _ _
  rw [← hn]
  erw [← Scheme.preimage_basicOpen_top f (-vectorOpenPivotRatio e 2)]
  erw [← ratio,← Scheme.Hom.comp_preimage,hf]

#print axioms actualOriginCoordinateOpen
end Q484.HeightFull
