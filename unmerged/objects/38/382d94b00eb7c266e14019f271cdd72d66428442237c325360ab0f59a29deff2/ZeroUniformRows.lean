import Q484.QuantFull.ZeroCharacterSection
import Q484.ChartPhysical.UniformPresentedRows
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
theorem zeroUniformRows {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A)
    (e : (Fin 0 → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin 0 → ℂ))
    (Z : E.total.left.Opens) {ρ : Type} [Fintype ρ] (X : ρ → Γ(E.total.left,Z))
    (present : SourcePresentation E Z X)
    {dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (bix : Fin dim ≃ Fin 0 ⊕ T) (ιe : Fin l ≃ Letter (Fin 0 ⊕ T))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ Z)
    {power : ℕ} (hp : 2 ≤ power)
    (u : T → ℂ) (target : ℝ)
    {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (k : ℕ) :
    let C := receivingRegular E Z X hx
    ∀ D : Fin 0 → Γ(E.total.left,C.U) → Γ(E.total.left,C.U),
      ∃ d : ℕ, ∀ α : {x : ℝ // 0 ≤ x}, ∃ b : ℕ, ∀ m aux, PaperScale m aux →
      ∀ᶠ j in atTop, uniformRowsAt (L := L) E C e exp t bix ιe mark u D
        target k power d α b (m j) (aux j) := by
  intro C D
  have ker : ∀ z : Fin 0 → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a := by
    intro z
    rw [Subsingleton.elim z 0,map_zero,map_zero]
    exact ⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩
  exact uniformPresentedRows (L:=L) E e exp hexp onto ker t Z X present
    (zeroCharacterSection E t) bix ιe mark hx hp u target k D (fun _ _ _ i => Fin.elim0 i)

#print axioms zeroUniformRows
end Q484.OneEquation
