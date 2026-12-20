import Q484.HeightFull.RankArchTorusSectionOdd
import Q484.HeightFull.RankArchVectorAxis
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

variable (k : Fin E.degree) (σ : F →ₐ[L] ℂ)
def rankArchTorusBetaZero (x : E.ambientPoints F) : F :=
  if E.project _ x = 0 then 0 else rankArchTorusSectionBeta E e s c k x

include data σ in
theorem rankArchTorusSectionAxis (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {G B D : Type} [AddCommGroup G] [AddCommGroup B] [Field D] (τ : F →+* D)
    (π : G →+ B) (h : G →+ E.ambientPoints F)
    (ker : ∀ x, π x = 0 → h x = 0)
    (proj : ∀ x, π x ≠ 0 → E.project _ (h x) ≠ 0) :
    let b := fun x => τ (rankArchTorusBetaZero E e s c k (h x))
    ∀ a u, π a = 0 ∨ π u = 0 ∨ π a + π u = 0 → b (a+u) = b a + b u := by
  apply rankArchVectorAxis π h ker (fun x => τ (rankArchTorusBetaZero E e s c k x))
  · simp [rankArchTorusBetaZero]
  intro x hx
  have hn := proj x hx
  simp only [rankArchTorusBetaZero,map_neg,neg_eq_zero,if_neg hn,
    rankArchTorusSectionOdd E e s c g₂ data k σ deg hc hs (h x) hn]

#print axioms rankArchTorusSectionAxis
end
end Q484.HeightFull
