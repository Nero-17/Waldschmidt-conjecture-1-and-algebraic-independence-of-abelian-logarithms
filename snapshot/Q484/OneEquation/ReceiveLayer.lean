import Q484.QuantFull.EventualPhysicalCosts
import Q484.OneEquation.JointChartRows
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
theorem inversePeriodChart {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
    (e : (I → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (I → ℂ)) :
    (periodMatrix e t)⁻¹ = LinearMap.toMatrix' (e.trans t).symm.toLinearMap := by
  apply Matrix.inv_eq_right_inv
  let f := e.trans t
  change LinearMap.toMatrix' f.toLinearMap * LinearMap.toMatrix' f.symm.toLinearMap = 1
  rw [← LinearMap.toMatrix'_comp]
  have he : f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro z
    exact f.apply_symm_apply z
  rw [he, LinearMap.toMatrix'_id]

#print axioms inversePeriodChart

def ReceiveLayer {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (u : T → ℂ)
    (D₁ : letI := (sectionConstants C).toAlgebra
      Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
    (R : E.points × Additive (T → Kˣ)) (k d c w : ℕ)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) (point₀ : Fin n ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (cost T₁ C₂ K₂ C₀ b₀ cGrid accuracy : ℝ) (m D : ℕ) : Prop :=
    let expE := exp.comp e.toLinearMap.toAddMonoidHom
    let u₀ := Sum.elim (e.symm mark) (complexTorusFrame.symm u)
    let v := Sum.elim (t mark) u
    let Ψ := LinearMap.toMatrix' (e.trans t).symm.toLinearMap
    let U := ω • period (T := T) Ψ ω⁻¹
    let v₀ := markedPlace σ.toRingHom
    ∀ [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})],
    let z := max (10 * ((2*(k+1+65):ℕ):ℝ)) (cost+3)
    let E₁ := 2*(2*(z+1)+1)
    let τ := groundMap p σ
    let Γ := fun i => (⟨point₀ i,mem i⟩ : cmBaseClosure p σ)
    let N := m^(k+1)
    let ef := (k+1)*(Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + Fintype.card T + 1)+1
    ∀ [NeZero N], ¬ p ∣ N →
    ∀ (F : IntermediateField K L) [NumberField F] [FiniteDimensional K F] [Normal K F]
      (Q : vectorPoints E T F),
    N • Q = vectorMarked E T R →
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T F L Q) = complexProductExp expE ((N : ℂ)⁻¹ • u₀) →
    letI := vectorAction E T F
    ∀ (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
        (vectorTower E T F L (label w)) = periodValue (complexProductExp expE) N w) →
    ∀ (hi : Function.Injective label)
      (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
      (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
      (incl : ∀ v, ↥(cmBaseClosure p σ) →+* receiveField F p v₀ v),
      (∀ v, Isometry (incl v)) → (∀ v a, incl v (τ a) =
        algebraMap F (receiveField F p v₀ v) (algebraMap K F a)) →
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^ef →
    ∀ (σ₀ : F →ₐ[ℚ] ℂ), (∀ x : F, σ₀ x = algebraMap L ℂ (x : L)) →
    ∀ im : F, σ₀ im = Complex.I → ∀ ζ : F, σ₀ ζ = ZMod.stdAddChar (1 : ZMod N) →
      ζ ^ N = 1 →
      towerArithmetic C bix ιe (fun i => ⇑(D₁ i)) p v₀ m d c w label Q ∧
        QualitativeRows K m D (k+1) l p ιe E₁ K₂ C₀ accuracy
          b₀ cGrid cost T₁ C₂ F v₀ (fun w l => incl w (Γ l)) ω U v σ₀

end Q484.OneEquation
