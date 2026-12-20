import Q484.ChartPhysical.MixedSourceOpen
import Q484.ChartPhysical.MixedSourcePresentation

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart
open Q484.Readout Q484.ReceivingFull Q484.Main Q484.TangentBase Q484.Spread

theorem presentedOpen {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A)
    (Z : E.total.left.Opens) {ρ : Type} [Fintype ρ] (X : ρ → Γ(E.total.left,Z))
    (present : SourcePresentation E Z X) {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ Z) :
    ∃ (Idx : Type) (_ : Fintype Idx) (f : A.variety.left ⟶ space Idx K) (i : Idx),
      f ⁻¹ᵁ U K i ≠ ⊥ ∧
      (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ (receivingRegular E Z X hx).U := by
  cases present with
  | @chart r emb closed i he hi q hq s hs a b δ p w hb =>
    obtain ⟨Idx,inst,f,j,hj,hf⟩ := mixedSourceOpen E emb i he δ hx
    exact ⟨Idx,inst,f,j,hj,hf.le⟩

#print axioms presentedOpen
end Q484.QuantTheta
