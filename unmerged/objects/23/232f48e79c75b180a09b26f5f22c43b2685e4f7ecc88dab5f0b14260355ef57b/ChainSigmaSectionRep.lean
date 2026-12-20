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
theorem chainSigmaSectionRep {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (M : ManyNodeVectorModel K) (g₂ : K) (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (g₃ : K) [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (image : Set.range M.e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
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
  have h₁ : C.a₁ = 0 := by simp [C,W,WeierstrassCurve.baseChange,WeierstrassCurve.map,markedShort]
  have h₂ : C.a₂ = 0 := by simp [C,W,WeierstrassCurve.baseChange,WeierstrassCurve.map,markedShort]
  have h₃ : C.a₃ = 0 := by simp [C,W,WeierstrassCurve.baseChange,WeierstrassCurve.map,markedShort]
  have h₄ : C.a₄ = algebraMap K ℂ W.a₄ := (IsScalarTower.algebraMap_apply K K ℂ _).symm
  have h₆ : C.a₆ = algebraMap K ℂ W.a₆ := (IsScalarTower.algebraMap_apply K K ℂ _).symm
  obtain ⟨P,hp⟩ := vectorPlaneTriple M.e C
    (vectorCubicEquation M.e M.he W.a₄ W.a₆ image C h₁ h₂ h₃ h₄ h₆)
  have hinj := vectorPlaneTripleInj M.e M.he C P hp
  have good (v : M.A.pointsOver ℂ) (hv0 : v ≠ 0) : tripleToAffine C (P v) = u v := by
    obtain ⟨z,rfl⟩ := data.onto v
    obtain ⟨hv,hh⟩ := data.chart z hv0
    obtain ⟨h,he⟩ := aff z (mt (data.hz z).mp hv0)
    have hn : (P (data.projC z)).val 2 ≠ 0 := ((hp _).mem 2).mpr hv
    have hd (j : Fin 3) : (P (data.projC z)).val j / (P (data.projC z)).val 2 = ![data.X z,data.Y z/2,1] j := by
      have hc := (hp (data.projC z)).chart 2 hv j
      have hcoord : affineCoord ((data.projC z).toMul.left ≫ M.e) 2 hv j = ![data.X z,data.Y z/2,1] j := (chartEval M.e 2 (data.projC z).toMul hv j).symm.trans (congrFun hh j)
      rw [hc,hcoord,mul_div_cancel_left₀ _ hn]
    rw [law,he]
    change Point.toAffine C (P (data.projC z)).val = _
    rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff C _).mpr (P _).property) hn,
       WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hd 0,hd 1⟩
  apply vectorPlaneTripleRep M.e C P hp u
  intro y
  by_cases hy : y = 0
  · subst y
    obtain ⟨v,hv⟩ := u.surjective (tripleToAffine C (P 0))
    by_cases h : v = 0
    · subst v; exact hv.symm
    · exact (h (hinj ((good v h).trans hv))).elim
  · exact good y hy
#print axioms chainSigmaSectionRep
end Q484.HeightFull
