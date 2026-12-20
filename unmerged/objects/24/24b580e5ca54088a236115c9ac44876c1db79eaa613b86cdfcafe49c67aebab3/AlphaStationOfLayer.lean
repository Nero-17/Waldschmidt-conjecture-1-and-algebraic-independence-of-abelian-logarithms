import Q484.QuantFull.TowerCommonSource
import Q484.QuantFull.AlphaStation
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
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


open Q484.General Q484.TraceNext Q484.OnePlaceFull Q484.ExtensionsFull Q484.TraceComplex
open Q484.Upper Q484.OneEquation
set_option maxHeartbeats 18000000

theorem alphaStationOfLayer {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ] {A : AbelianVariety K}
    [CharZero L] [IsAlgClosed L] [IsGalois K L] [AlgebraicGeometry.IsIntegral A.variety.left]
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
    (hP : letI := (sectionConstants C).toAlgebra
      ∀ i a, aeval C.coord (P i a) = D₁ i (C.coord a))
    (R₀ : E.points × Additive (T → Kˣ))
    (k d w c : ℕ) (hw : 1 ≤ w) [Nonempty (Fin n ⊕ T)]
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) (point₀ : Fin n ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (θ target C₂ : ℝ) (hθ : 0 < θ) (h₂ : 2 ≤ C₂)
    {seq aux : ℕ → ℕ} (hs : PaperScale seq aux) :
    let α : {x : ℝ // 0 ≤ x} := ⟨(1+θ)*exponent l k/2, by unfold exponent; positivity⟩
    ∀ᶠ j in atTop,
    let m := seq j
    ∀ (b : ℕ) (C₀ cost E₁ b₀ cGrid accuracy : ℝ),
    towerCutExponent k d b + 41 ≤ C₀ →
    ((towerLargeExponent d w + 130:ℕ):ℝ) ≤ cost - 1 →
    uniformRowsAt (L := L) E C e exp t bix ιe mark u (fun i => D₁ i) target k k d α b m (aux j) →
    AlphaLayer (L := L) (p := p) E C e exp t bix ιe mark u D₁ R₀ k d c w
      σ point₀ mem α.val E₁ cost target C₂ (nodeK l c c 1) C₀ b₀ cGrid accuracy m (aux j) →
    let expE := exp.comp e.toLinearMap.toAddMonoidHom
    let u₀ := Sum.elim (e.symm mark) (complexTorusFrame.symm u)
    let v := Sum.elim (t mark) u
    let Ψ := LinearMap.toMatrix' (e.trans t).symm.toLinearMap
    let U := ω • period (T := T) Ψ ω⁻¹
    AlphaStation (L := L) (p := p) E T (Fin n) R₀ expE u₀ v ιe ω U σ point₀ mem
      k θ E₁ cost target C₂ (nodeK l c c 1) C₀ b₀ cGrid accuracy m (aux j) := by
  intro α
  let ef := k*(Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + Fintype.card T + 1)+1
  filter_upwards [towerCommonSource (L:=L) E C e exp t bix ιe mark u D₁ P hP R₀
    k d ef w c hw θ target C₂ hθ h₂ hs] with j src
  intro m b C₀ cost E₁ b₀ cGrid accuracy hC hcost rows layer expE u₀ v Ψ U
  unfold AlphaStation
  intro α' v₀ maxpl hov τ Γ N ef' nz hpN F nf fin normal Q hQ hdiv
  letI := vectorAction E T F
  intro label hl hi ho hf incl iso baseEq hdis σ₀ hσ₀ im him root hroot' hroot
  unfold AlphaLayer at layer
  obtain ⟨tower,recv⟩ := layer hpN F Q hQ hdiv label hl hi ho hf incl iso baseEq hdis
    σ₀ hσ₀ im him root hroot' hroot
  refine ⟨?_,recv⟩
  exact src b C₀ cost hC hcost rows p v₀ σ₀ hσ₀ im him label hl Q hi ho hf hdiv
    root hroot' hroot _ (fun _ => rfl) hQ hdis tower (fw F)

#print axioms alphaStationOfLayer
end Q484.QuantTheta
