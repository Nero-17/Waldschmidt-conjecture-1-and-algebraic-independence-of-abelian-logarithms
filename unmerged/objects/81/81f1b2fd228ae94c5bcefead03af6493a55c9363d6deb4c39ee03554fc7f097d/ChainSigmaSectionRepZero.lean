import Q484.SingleCrystal.ChainSigmaSectionCast
import Q484.HeightFull.MarkedArchProjected
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height Q484.JointCrystal
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
theorem chainSigmaSectionRepZero {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (M : ManyNodeVectorModel K) (g₂ : K) (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (g₃ : K) [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (zero : ∃ hv : (0 : M.A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ M.e ⁻¹ᵁ U K 1,
      pivotRatios M.e 1 (0 : M.A.pointsOver ℂ) hv = ![0,1,0])
    (u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    {exp : ℂ →+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point}
    (law : ∀ z, u (data.projC z) = exp z)
    (aff : ∀ z, data.S z ≠ 0 → ∃ h, exp z = .some (data.X z) (data.Y z/2) h) :
    ∀ y : M.A.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i hi j := by
  let W := markedShort g₂ g₃
  let C := ((W.baseChange K).baseChange ℂ).toProjective
  intro y
  obtain ⟨P,hP⟩ := tripleToAffine_surjective C (u y)
  refine ⟨P,hP,?_⟩
  change Point.toAffine C P.val = u y at hP
  by_cases hy : y = 0
  · subst y
    obtain ⟨hv,hh⟩ := zero
    have hz : P.val 2 = 0 := by
      by_contra hn
      rw [map_zero,Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff C _).mpr P.property) hn] at hP
      contradiction
    have hx := X_eq_zero_of_Z_eq_zero P.property.2 hz
    refine ⟨1,hv,fun j => ?_⟩
    have hc : affineCoord ((0 : M.A.pointsOver ℂ).toMul.left ≫ M.e) 1 hv j = ![0,1,0] j :=
      (chartEval M.e 1 (0 : M.A.pointsOver ℂ).toMul hv j).symm.trans (congrFun hh j)
    rw [hc]
    fin_cases j <;> simp [hz,hx]
  obtain ⟨z,rfl⟩ := data.onto y
  obtain ⟨hv,hh⟩ := data.chart z hy
  obtain ⟨h,he⟩ := aff z (mt (data.hz z).mp hy)
  rw [law,he] at hP
  have hn : P.val 2 ≠ 0 := by
    intro hz
    rw [Point.toAffine_of_Z_eq_zero hz] at hP
    contradiction
  rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff C _).mpr P.property) hn,
      WeierstrassCurve.Affine.Point.some.injEq] at hP
  refine ⟨2,hv,fun j => ?_⟩
  have hc : affineCoord ((data.projC z).toMul.left ≫ M.e) 2 hv j = ![data.X z,data.Y z/2,1] j :=
    (chartEval M.e 2 (data.projC z).toMul hv j).symm.trans (congrFun hh j)
  rw [hc,mul_comm]
  apply (div_eq_iff hn).mp
  fin_cases j
  · exact hP.1
  · exact hP.2
  · exact div_self hn
#print axioms chainSigmaSectionRepZero
end Q484.HeightFull
