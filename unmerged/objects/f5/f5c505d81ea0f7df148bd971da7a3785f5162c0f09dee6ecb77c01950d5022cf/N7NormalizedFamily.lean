import Q484.HeightFull.Rank61RootPeriods
import Q484.HeightFull.ActionArchOriginal
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.Crystal Q484.JointCrystal Q484.Signed.Direct
open Matrix MvPolynomial MarkedArchClassical
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
def N7NormalizedFamily {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (t : ∀ i, standardObject A e i ⟶ E.total) (c₀ g₂ : L) : Prop :=
  ∃ fam : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e t c₀ g₂,
    ∀ σ : L →+* ℂ, letI := σ.toAlgebra
      0 < ((fam σ).periods.a / (fam σ).periods.b).im ∧
      (fam σ).X = FW.wp (fam σ).periods ∧
      ∀ z, (fam σ).S z ≠ 0 → HasDerivAt (fam σ).ζ (-(fam σ).X z) z

#print axioms N7NormalizedFamily
end Q484.HeightFull
