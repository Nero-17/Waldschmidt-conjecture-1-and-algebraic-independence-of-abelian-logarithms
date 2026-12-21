import Q484.OneEquation.ReceiveLayer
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

open Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

open Q484.General
open scoped Fin.CommRing
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 20000000

open Q484.Signed Q484.Criterion Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Corners Q484.Compression

theorem layer_of_receive {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [Algebra K L] [CharZero L] [IsAlgClosed L] [IsGalois K L] [Algebra L ℂ] [IsScalarTower K L ℂ] {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left]
    (E : VectorExtension A) {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (u : T → ℂ)
    (D₁ : letI := (sectionConstants C).toAlgebra
      Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hp : letI := (sectionConstants C).toAlgebra
      ∀ i a, aeval C.coord (P i a) = D₁ i (C.coord a))
    (R₀ : E.points × Additive (T → Kˣ))
    (target : ℝ) (k d : ℕ) (α : {x : ℝ // 0 ≤ x}) (b w c : ℕ) [Nonempty (Fin n ⊕ T)]
    (hw : 1 ≤ w) {seq aux : ℕ → ℕ} (hs : PaperScale seq aux)
    (hr : ∀ᶠ j in atTop, uniformRowsAt (L := L) E C e exp t bix ιe mark u (fun i => ⇑(D₁ i))
      target k (k+1) d α b (seq j) (aux j))
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [prime : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) (point₀ : Fin n ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (C₁ cost C₂ : ℝ) (hα : α.val = exponent l (k+1))
    (hC₂ : 2 ≤ C₂) (hC : towerCutExponent k d b + 41 ≤ C₁)
    (hcost : ((towerLargeExponent d w+130:ℕ):ℝ) ≤ cost) :
    ∀ᶠ j in atTop, ∀ K₂ C₀ b₀ cGrid accuracy : ℝ,
    ReceiveLayer (L := L) (p := p) E C e exp t bix ιe mark u D₁ R₀ k d c w σ point₀ mem
      cost target C₂ K₂ C₀ b₀ cGrid accuracy (seq j) (aux j) →
    LayerRows (L := L) (p := p) E T (Fin n) (exp.comp e.toLinearMap.toAddMonoidHom) R₀
      (Sum.elim (e.symm mark) (complexTorusFrame.symm u)) (Sum.elim (t mark) u)
      k ιe ω (ω • period (periodMatrix e t)⁻¹ ω⁻¹) σ point₀ mem
      ((2:ℝ)^30*((2*l+2:ℕ):ℝ)+2^30*((2*c:ℕ):ℝ)) C₁ cost target C₂
      K₂ C₀ b₀ cGrid accuracy (seq j) (aux j) := by
  rw [inversePeriodChart]
  let ef := (k+1)*(Fintype.card (Fin n)^2 + Fintype.card (Fin n) + 1 + Fintype.card T + 1)+1
  have hα' : 2*α.val = (1+(1:ℝ))*exponent l (k+1) := by rw [hα]; ring
  filter_upwards [eventualPhysicalCosts (L := L) E C e exp t bix ιe mark u D₁ P hp R₀
    target k (k+1) d α b ef w c hw hs hr] with j hj
  intro K₂ C₀ b₀ cGrid accuracy recv
  unfold LayerRows
  intro v₀ hm hov z E₁ τ Γ N ef' nz hN F nf fin normal Q hQ hdiv
  letI := vectorAction E T F
  intro label hlab hi ho hf incl isom hincl bound σ₀ hσ₀ im him ζ hζ hroot
  have pair := recv hN F Q hQ hdiv label hlab hi ho hf incl isom hincl bound σ₀ hσ₀ im him ζ hζ hroot
  exact ⟨hj p v₀ 1 C₁ cost C₂ (2*c) hα' le_rfl hC₂ hC hcost
    σ₀ hσ₀ im him label hlab Q hi ho hf hdiv ζ hζ hroot hQ bound pair.1, pair.2⟩

#print axioms layer_of_receive
end Q484.OneEquation
