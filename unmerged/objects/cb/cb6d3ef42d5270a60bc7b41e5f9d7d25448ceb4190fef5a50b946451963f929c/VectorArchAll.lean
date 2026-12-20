import Q484.HeightFull.VectorArchOne
import Q484.HeightFull.VectorArchSelect
import Q484.HeightFull.VectorArchShort
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
local notation "W" => (markedShort g₂ g₃)
variable [(W).IsElliptic]
    [GrpObj (vectorCubic (W).a₄ (W).a₆)] [IsCommMonObj (vectorCubic (W).a₄ (W).a₆)]
    [Smooth (vectorCubic (W).a₄ (W).a₆).hom] [GeometricallyConnected (vectorCubic (W).a₄ (W).a₆).hom]

theorem vectorArchAll :
    let A := vectorCubicAbelianClassical (W).a₄ (W).a₆ (vectorCubicConnected (W).a₄ (W).a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding (W).a₄ (W).a₆
    IsClosedImmersion e ∧ e ≫ projection (Fin 3) K = A.variety.hom ∧
    ∀ (_ : Q484.Rank.BostDimension A)
      (_ : ∀ σ : K →+* ℂ, letI := σ.toAlgebra
                           letI := vectorArchShortElliptic g₂ g₃ σ
                           VectorArchInput (A:=A) e W),
      ∃ E : VectorExtension A, E.universal ∧ E.degree = 1 ∧
      VectorAffineModel (A:=A) e ![0,0,0,(W).a₄,(W).a₆] ∧
      ∃ (t : ∀ k, standardObject A e k ⟶ E.total) (c : Fin E.degree → K) (k : Fin E.degree),
        (∀ i, t i ≫ E.projection = standardMap A e i) ∧ c k ≠ 0 ∧
        VectorArchReadout e E t c k ∧
        Nonempty (∀ σ : K →+* ℂ, letI : Algebra K ℂ := σ.toAlgebra
                                  MarkedArchClassical E e t (c k) g₂) := by
  intro A e
  have cl := vectorCubicClosed (W).a₄ (W).a₆
  haveI : IsClosedImmersion e := cl.1
  refine ⟨cl.1,cl.2.1,?_⟩
  intro classification input
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := vectorArchShort g₂ g₃
  let σ₀ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  letI := σ₀.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ₀
  obtain ⟨E,hu,hd,m,t,c,k,ht,hc,hn,readout⟩ :=
    vectorArchSelect W h₁ h₂ h₃ classification (input σ₀)
  refine ⟨E,hu,hd,m,t,c,k,ht,hn,readout,⟨?_⟩⟩
  intro σ
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  have result := vectorArchOne (A:=A) e W cl.2.1 cl.2.2.1 h₁ h₂ h₃ E hd t c k hc readout (input σ)
  rw [h₄] at result
  exact Classical.choice result
#print axioms vectorArchAll
end Q484.HeightFull

