import Q484.QuantFull.ScaledTowerCosts
import Q484.QuantFull.UniformPhysicalCosts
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

open Q484.General
open scoped Fin.CommRing
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 20000000

def towerArithmetic {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n dim l N : ℕ} [NeZero N]
    {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (m d c w : ℕ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F) : Prop :=
    let σ := Unit ⊕ (Option (Fin dim) × ρ)
    let R := smoothR m
    let H := (m:ℝ)*R^(d+3)
    ∃ (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
      (ok : Bool × FinitePlace F → FullGrid (Fin n) N → Prop)
      (arch : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
      (recvHeight : ℝ) (sample : Finset (FullGrid (Fin n ⊕ T) N))
      (B₀ B G₁ : ℝ) (H₁ : FinitePlace F → ℝ),
    (∀ v, (label v).1 = pureLabel (fun i => v (.inl i))) ∧
    sample.Nonempty ∧ sample.card = ⌈R^31⌉₊^2 ∧
    0 ≤ recvHeight ∧ recvHeight ≤ (m:ℝ)*R^w ∧
    0 ≤ B₀ ∧ B₀ ≤ R^w ∧ B ≤ R^w ∧ 0 ≤ G₁ ∧ G₁ ≤ R^w ∧
    (∀ y, jointEnvelope (K := F) (fun z => ∃ i, trueVectorTuple bix C label Q y i = z) B₀) ∧
    0 ≤ B ∧
    (∀ (v : InfinitePlace F) (b : Bool) z, arch (b,v) z →
      rowHeight C (if b then 0 else Q.1) pureLabel z v.embedding ≤ Real.exp B) ∧
    (∀ v, 0 ≤ H₁ v) → (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (H₁ v)) ∧
    (∀ (v : FinitePlace F) (s : Bool) z, ok (s,v) z →
      ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel z) j t,
      v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q.1) pureLabel z j).toMul.left
        (keep j)) ≤ Real.exp (H₁ v)) ∧
    (∀ s, coefficientCost s H₁ (fun _ => 0) ≤ G₁) ∧
    let bad := fun v : FinitePlace F => markedBad (T := T) (fun t => ok (t,v))
    let bad' := fun v : InfinitePlace F => markedBad (T := T) (fun t => arch (t,v))
    (∀ v x, (sample.filter fun y => x+y ∈ bad v).card ≤ c) ∧
    (∀ v x, (sample.filter fun y => x+y ∈ bad' v).card ≤ c) ∧
    (∀ [Fintype (BoundedFrequency l m)] (bits : ℕ) (poly : BoundedFrequency l m → MvPolynomial σ F),
      (bits:ℝ) ≤ H →
      (∀ w, (poly w).totalDegree ≤ ⌊H⌋₊) →
      jointEnvelope (K := F) (fun z => ∃ w a, (poly w).coeff a = z) (2*H) →
      (∀ (τ : F →+* ℂ) w a, ‖τ ((poly w).coeff a)‖ ≤ Real.exp (2*H)) →
      (∀ (v : FinitePlace F) w a, v ((poly w).coeff a) ≤ (v ((2:F)^bits))⁻¹) →
      let rows := fun freq : BoundedFrequency l m =>
        let b₁ := fun y : FullGrid (Fin n ⊕ T) N => letterCoeff (poly freq) (mixedCoordinates bix (mixedDirectionIndex bix ιe)
          C D ((y.1.val : F) / N) (fun a => (gridBlock Q label y (a.map bix)).1))
        let extra := fun y => torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe freq)
          (fun i => (pureColumnWeight bix ιe freq i : F))
        let tor := fun y => torusJet (gridTorus label Q y) (sourceTorusFreq ιe freq)
          (fun i => (gridWeight ιe (sourceTorusFreq ιe freq) i : F))
        fun y => Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b₁ y) (extra y)) (tor y)
      ∀ (w : ↥(receivingPlaces F v₀)) freq i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ jetOrder m →
      ‖algebraMap F (receiveField F p v₀ ((receivingIndex F v₀).symm w))
        (rows freq i k)‖ ≤ (2:ℝ)^recvHeight)

end Q484.QuantTheta
