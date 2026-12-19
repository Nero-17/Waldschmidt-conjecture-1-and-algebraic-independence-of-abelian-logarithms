import Q484.OneEquation.LayerOfReceive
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

theorem missing_receive_layer {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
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
    (target : ℝ) (k d : ℕ) [Nonempty (Fin n ⊕ T)]
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [prime : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) (point₀ : Fin n ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (rows : ∀ α : {x : ℝ // 0 ≤ x}, ∃ b : ℕ, ∀ seq aux, PaperScale seq aux →
      ∀ᶠ j in atTop, uniformRowsAt (L := L) E C e exp t bix ιe mark u (fun i => ⇑(D₁ i))
        target k (k+1) d α b (seq j) (aux j))
    (bad : ∀ K₁ C₁ : ℝ, 0 ≤ C₁ → ∀ cost C₂ : ℝ, 45 ≤ cost →
      ∃ m D, PaperScale m D ∧ ∃ accuracy : ℝ, 0 < accuracy ∧
        ∀ K₂ C₀ b₀ cGrid : ℝ, 0 ≤ C₀ → 43 ≤ b₀ →
          b₀+5 ≤ max (10 * ((2*(k+1+65):ℕ):ℝ)) (cost+3) → b₀+2 ≤ cGrid →
        ∃ᶠ r in atTop, ¬ LayerRows (L := L) (p := p) E T (Fin n) (exp.comp e.toLinearMap.toAddMonoidHom)
          R₀ (Sum.elim (e.symm mark) (complexTorusFrame.symm u)) (Sum.elim (t mark) u)
          k ιe ω (ω • period (periodMatrix e t)⁻¹ ω⁻¹) σ point₀ mem
          K₁ C₁ cost target C₂ K₂ C₀ b₀ cGrid accuracy (m r) (D r)) :
    ∀ (c w : ℕ), 1 ≤ w → ∀ cost C₂ : ℝ,
      ((towerLargeExponent d w+130:ℕ):ℝ) ≤ cost → 2 ≤ C₂ →
    ∃ m D, PaperScale m D ∧ ∃ accuracy : ℝ, 0 < accuracy ∧
      ∀ K₂ C₀ b₀ cGrid : ℝ, 0 ≤ C₀ → 43 ≤ b₀ →
        b₀+5 ≤ max (10 * ((2*(k+1+65):ℕ):ℝ)) (cost+3) → b₀+2 ≤ cGrid →
      ∃ᶠ r in atTop, ¬ ReceiveLayer (L := L) (p := p) E C e exp t bix ιe mark u D₁ R₀ k d c w
        σ point₀ mem cost target C₂ K₂ C₀ b₀ cGrid accuracy (m r) (D r) := by
  let α : {x : ℝ // 0 ≤ x} := ⟨exponent l (k+1), by unfold exponent; positivity⟩
  obtain ⟨b,hr⟩ := rows α
  let C₁ := towerCutExponent k d b + 41
  have hC₁ : 0 ≤ C₁ := by unfold C₁ towerCutExponent; positivity
  intro c w hw cost C₂ hcost hC₂
  have h45 : 45 ≤ cost := by
    refine le_trans ?_ hcost
    exact_mod_cast (show 45 ≤ towerLargeExponent d w+130 by omega)
  obtain ⟨m,D,hs,accuracy,hacc,fail⟩ := bad
    ((2:ℝ)^30*((2*l+2:ℕ):ℝ)+2^30*((2*c:ℕ):ℝ)) C₁ hC₁ cost C₂ h45
  have link := layer_of_receive (L := L) (p := p) E C e exp t bix ιe mark u D₁ P hp R₀ target
    k d α b w c hw hs (hr m D hs) σ point₀ mem C₁ cost C₂ rfl hC₂ le_rfl hcost
  refine ⟨m,D,hs,accuracy,hacc,?_⟩
  intro K₂ C₀ b₀ cGrid hC₀ hb₀ hb hc
  exact ((fail K₂ C₀ b₀ cGrid hC₀ hb₀ hb hc).and_eventually link).mono
    fun r h recv => h.1 (h.2 K₂ C₀ b₀ cGrid accuracy recv)

#print axioms missing_receive_layer
end Q484.OneEquation
