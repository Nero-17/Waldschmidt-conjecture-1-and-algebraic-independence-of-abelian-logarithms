import Q484.QuantFull.UniformQualitativeRows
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

open Q484.General Q484.Criterion Q484.TraceNext Q484.OnePlaceFull Q484.Upper
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000
def receivePolyAt {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    {E : VectorExtension A} {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (m aux k d s b₀ : ℕ) [NeZero (m^(k+1))]
    {F : Type} [Field F] [NumberField F] [Algebra K F]
    (label : (Fin n ⊕ T → ZMod (m^(k+1))) →+ vectorPoints E T F) : Prop :=
    let N := m^(k+1)
    let R := smoothR m
    let H := (m:ℝ)*R^(d+3)
    let σ := Unit ⊕ (Option (Fin dim) × ρ)
    let scale := precision (exponent l (k+1)) m aux
    let J := jetOrder m
    let cut := ⌈42 * scale⌉₊
    let limit := scale*R^(b₀-1)
    let χ := fun u : BoundedFrequency l m => sourceTorusFreq ιe u
    let weights := fun u => gridWeight ιe (χ u)
    ∀ (bits : ℕ) (q : BoundedFrequency l m → MvPolynomial σ F),
      (bits:ℝ) ≤ H →
      (∀ u, ((q u).totalDegree:ℝ) ≤ H) →
      (∀ u (τ : F →+* ℂ), Real.log (1 + ∑ a ∈ (q u).support, ‖τ ((q u).coeff a)‖) ≤ H) →
      (∀ w, (q w).totalDegree ≤ ⌊H⌋₊) →
      jointEnvelope (K := F) (fun z => ∃ w a, (q w).coeff a = z) (2*H) →
      (∀ (τ : F →+* ℂ) w a, ‖τ ((q w).coeff a)‖ ≤ Real.exp (2*H)) →
      (∀ (v : FinitePlace F) w a, v ((q w).coeff a) ≤ (v ((2:F)^bits))⁻¹) →
    let Y := FullGrid (Fin n ⊕ T) N
    let h := mixedDirectionIndex bix ιe
    let P₀ := fun u y (j : Fin l → ℕ) => mixedGridPolynomial bix h C D label y cut (max J (∑ i, j i)) (q (u : BoundedFrequency l m)) j
    let t := fun (u : BoundedFrequency l m) y => torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe u)
      (fun i => (pureColumnWeight bix ιe u i : F))
    let P := fun u y => Q484.Mixed.jetConvolution (P₀ u y) (fun j => MvPolynomial.C (t u y j))
    let t₀ := ιe.symm (.inl ())
    let W₁ := fun u => markedWeight (Fin n) (χ u) t₀ (fun i => (weights u i : F))
    let Z := fun u (y : Y) j => correctedTorusJet (Fin n) y.1.val N (gridRoot label y) (χ u) t₀ (W₁ u) cut j
    jetRowCosts p place J (fun u y j d => (Q484.Mixed.jetConvolution (P u y) (Z u y) j).coeff d)
      R s limit limit limit
end Q484.QuantTheta
