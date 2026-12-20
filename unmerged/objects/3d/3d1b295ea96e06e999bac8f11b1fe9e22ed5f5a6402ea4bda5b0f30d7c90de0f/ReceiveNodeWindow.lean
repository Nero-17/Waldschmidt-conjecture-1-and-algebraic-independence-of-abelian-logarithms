import Q484.ReceiveOrbit.UniformReceiveRows
import Q484.MovingCompare.Spaces
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

open Q484.General

open Q484.MovingCompare NumberField
open scoped NumberField
noncomputable section

def nodeAccuracy (E₁ accuracy : ℝ) := max (E₁+3) accuracy + 4
def nodeC (d k b : ℕ) (E₁ accuracy : ℝ) :=
  max 0 (receiveExponent d k b (nodeAccuracy E₁ accuracy) + 45)
def nodeRank (c s : ℕ) (δ : ℝ) := ⌈δ + 2*(c:ℝ) + 4*(s:ℝ)⌉₊
def nodeK (l c s : ℕ) (δ : ℝ) :=
  (2:ℝ)^30 * ((2*l+2:ℕ):ℝ) + 2^30 * (nodeRank c s δ:ℝ)

theorem nodeParameters (l c s d k b : ℕ) (E₁ accuracy b₀ u δ : ℝ)
    (hb : 43 ≤ b₀) (hu : b₀+2 ≤ u) (ha : 0 < accuracy) :
    0 ≤ exponent l k ∧ 0 ≤ nodeAccuracy E₁ accuracy ∧ 0 ≤ nodeC d k b E₁ accuracy ∧
      43 ≤ b₀ ∧ b₀+5 ≤ max (10 * ((2*(k+65):ℕ):ℝ)) (u+3) ∧ b₀+2 ≤ b₀+2 ∧
      (2:ℝ)^30 * ((2*l+2:ℕ):ℝ) + 2^30 * (nodeRank c s δ:ℝ) ≤ nodeK l c s δ ∧
      δ + 2*(c:ℝ) + 4*(s:ℝ) ≤ (nodeRank c s δ:ℝ) := by
  refine ⟨by unfold exponent; positivity, ?_, le_max_left _ _, hb, ?_, le_rfl, le_rfl, Nat.le_ceil _⟩
  · unfold nodeAccuracy
    linarith [le_max_right (E₁+3) accuracy]
  · exact le_trans (by linarith : b₀+5 ≤ u+3) (le_max_right _ _)

theorem receiveNodeWindow {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    {k d b m aux : ℕ} {E₁ accuracy cGrid : ℝ}
    (hr : receiveRowsAt (L := L) E C e exp t bix ιe D k k d (exponent l k)
      (nodeAccuracy E₁ accuracy) cGrid 0 b m aux) :
    let N := m ^ k
    let R := smoothR m
    let J := jetOrder m
    let scale := (m:ℝ)*(aux:ℝ)^(2*exponent l k)
    let sz := ⌊scale*R^cGrid⌋₊+1
    let ℓ := ⌈scale * R^(receiveExponent d k b (nodeAccuracy E₁ accuracy))⌉₊
    let C₀ := nodeC d k b E₁ accuracy
    let cut := ⌈42 * scale⌉₊
    0 < ℓ ∧ 1 ≤ R ∧ ℓ * ⌊R⌋₊^40 ≤ N ∧
    ((3 * (ℓ * ⌊R⌋₊^40) : ℕ) : ℝ) ≤ scale * R^C₀ ∧ ℓ ≤ m^2 ∧
    (cut:ℝ) ≤ scale * R ∧ 0 < N ∧ ∀ [NeZero N],
    ∀ {F : Type} [Field F] [NumberField F] [Algebra K F] [Algebra F L] [IsScalarTower K F L] [Normal K F]
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (hlab : ∀ a, vectorEmbedding E T (towerPoints K L ℂ E.total)
        (algebraMap L ℂ) (vectorTower E T F L (label a)) =
        periodValue (complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)) N a)
      (hinj : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ a, label a = y)
      (q : BoundedFrequency l m → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
      (hdeg : ∀ u, ((q u).totalDegree:ℝ) ≤ (m:ℝ)*R^(d+3))
      (hsize : ∀ u (τ : F →+* ℂ), Real.log (1 + ∑ a ∈ (q u).support, ‖τ ((q u).coeff a)‖) ≤ (m:ℝ)*R^(d+3))
      (shift : Ideal (𝓞 F) → Fin n ⊕ T → ZMod N) (places : Finset (Ideal (𝓞 F))),
    let β := Fin ⌈Q484.Scales.X m^3⌉₊
    let Ω := (Fin k × β) × BoundedFrequency l m
    let Ψ := LinearMap.toMatrix' (e.trans t).symm.toLinearMap
    let χ := fun u : Ω => sourceTorusFreq ιe u.2
    let P := fun (u : Ω) (y : FullGrid (Fin n ⊕ T) N) =>
      Q484.Mixed.jetConvolution
        (fun j => mixedGridPolynomial bix (mixedDirectionIndex bix ιe) C D label y cut
          (max J (∑ i, j i)) (q u.2) j)
        (fun j => MvPolynomial.C (torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe u.2)
          (fun i => (pureColumnWeight bix ιe u.2 i : F)) j))
    ∀ v ∈ places, ∀ (i : (Fin n ⊕ T) → Fin sz) (φ : F →ₐ[K] ℂ),
      let x := fun a => ((i a).val : ℤ)
      let M := fun _ : Fin k =>
        ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix (fun a => (x a : ℂ))).submatrix ιe ιe)ᵀ
      ∃ g : (Matrix (Fin l) (Fin l) (ZMod N))ˣ,
      ∀ (r : Fin k × β) (u : BoundedFrequency l m),
      AnalyticRow J m ℓ ⌊R⌋₊ φ.toRingHom (fun a => (x a : F)) g (M r.1) (mixedOrder ιe N)
        (markAddEquiv (shift v)).toEquiv (P (r,u)) (fun y => y.1.val)
        (fun y => (label y.2.1).2.toMul) (χ (r,u)) (ιe.symm (.inl ()))
        (fun j => (gridWeight ιe (χ (r,u)) j : F)) cut
        ((2:ℝ)^(-(scale*R^(max (E₁+3) accuracy + 4)))) (2^(scale*R^C₀)) := by
  intro N R J scale sz ℓ C₀ cut
  unfold receiveRowsAt at hr
  obtain ⟨hl,hs,hn,hm,hside,hcut,hN,run⟩ := hr
  refine ⟨hl,hs,hn,hside,hm,hcut,hN,?_⟩
  intro nz F fld nf alg algl st norm label hlab hinj ho q hdeg hsize shift places β Ω Ψ χ P v _ i φ
  obtain ⟨g,hg⟩ := @run nz F (BoundedFrequency l m) _ _ _ _ _ label hlab hinj ho q id
    hdeg hsize (shift v) i φ
  exact ⟨g, fun _ u => hg u⟩

#print axioms receiveNodeWindow
end
end Q484.QuantTheta
