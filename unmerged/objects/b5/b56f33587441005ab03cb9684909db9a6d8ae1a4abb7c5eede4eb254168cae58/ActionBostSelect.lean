import Q484.HeightFull.ActionCubicExtension
import Q484.HeightFull.VectorArchInput
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (W : WeierstrassCurve.Affine K)
    [GrpObj (vectorCubic W.a₄ W.a₆)] [IsCommMonObj (vectorCubic W.a₄ W.a₆)]
    [Smooth (vectorCubic W.a₄ W.a₆).hom] [GeometricallyConnected (vectorCubic W.a₄ W.a₆).hom]
local notation "C₀" => ((W.baseChange K).baseChange ℂ).toProjective

theorem actionBostSelect [(C₀).IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    let A := vectorCubicAbelianClassical W.a₄ W.a₆ (vectorCubicConnected W.a₄ W.a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding W.a₄ W.a₆
    ∀ (_ : ActionBostClass A) (_ : VectorArchInput (A:=A) e W),
      ∃ E : VectorExtension A, E.universal ∧ E.degree = 1 ∧
      VectorAffineModel (A:=A) e ![0,0,0,W.a₄,W.a₆] ∧
      ∃ (t : ∀ k, standardObject A e k ⟶ E.total) (c : Fin E.degree → K) (k : Fin E.degree),
        (∀ i, t i ≫ E.projection = standardMap A e i) ∧ c ≠ 0 ∧ c k ≠ 0 ∧
        VectorArchReadout e E t c k := by
  intro A e classification r
  obtain ⟨cl,he,build⟩ := actionCubicExtension (F:=K) W h₁ h₂ h₃
  obtain ⟨E,hu,hd,get⟩ := (build r.coord).2 classification
  obtain ⟨model,c,t,k,hc,hn,_,ht,hr⟩ := get r.exp r.surj r.a r.b r.u r.v r.hi r.diff r.one
    r.norm r.zeros r.first r.second r.kernel r.aff
  exact ⟨E,hu,hd,model,t,c,k,ht,hc,hn,hr⟩
#print axioms actionBostSelect
end Q484.HeightFull

