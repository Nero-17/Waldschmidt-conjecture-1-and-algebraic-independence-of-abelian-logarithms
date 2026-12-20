import JCMKatz
import JCMFiber
namespace Q484.Katz
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.JointCrystal
open Q484.Projection.ProjectiveChart Q484.Height Q484.HeightFull WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Topology Classical
attribute [local instance] sectionAlgebra
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]

open Q484.AddChange Q484.Local

open Q484.AddGraph Q484.Main Q484.Curve
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
theorem jk_milne_fiber [IsAlgClosed L] [NumberField K] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine K) [(W.baseChange L).IsElliptic]
    [((W.baseChange L).baseChange ℂ).IsElliptic] [((W.baseChange K).baseChange ℂ).IsElliptic]
    (milne : A.MilneFiniteFlat)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (r : VectorArchInput (A:=A) e W)
    (exp : ℂ →+ ((W.baseChange L).baseChange ℂ).Point) (Λ : ℤ × ℤ →+ ℂ)
    (surj : Function.Surjective exp) (inj : Function.Injective Λ)
    (kernel : ∀ z, exp z = 0 ↔ ∃ v, Λ v = z)
    {F T : Type*} [AddCommGroup F] [Finite T]
    (j : (W.baseChange L).Point →+ F) (injJ : Function.Injective j)
    (n : ℕ) (hn : 0 < n)
    (left : {x : (W.baseChange L).Point // n • x = 0} ≃ T)
    (right : {y : F // n • y = 0} ≃ T)
    (x : (W.baseChange L).Point) (y : F) (hy : n • y = j x) :
    ∃! z : (W.baseChange L).Point, n • z = x ∧ j z = y := by
  exact cm_fiber_of_equal_labels j injJ n left right
    (jcm_div_of_entry77Rep (L := L) (A := A) e W milne he image h₁ h₂ h₃ r
      exp Λ surj inj kernel n hn) x y hy

end Q484.Katz
