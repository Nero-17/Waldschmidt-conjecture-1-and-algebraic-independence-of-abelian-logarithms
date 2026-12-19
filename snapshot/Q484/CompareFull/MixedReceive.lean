import Q484.CompareFull.MixedFixedNodes
import Q484.MixedFull.ProjectedLeft
import Q484.MixedFull.AllLiftedAnalyticRows
namespace Q484.CompareFull
open Q484.QuantTheta Q484.Main
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
open Q484.OneEquation
open scoped Matrix
set_option linter.unusedVariables false
open Q484.Division Q484.Local
open Q484.Mixed
open Q484.ChartPhysical Q484.FourierCut Q484.Arch
variable {I₁ T₂ : Type} [Fintype I₁] [Fintype T₂] [DecidableEq I₁] [DecidableEq T₂]
def QualitativeReceive (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (m D k d p : ℕ) [Fact p.Prime] (ιe : Fin d ≃ Letter (I₁ ⊕ T₂)) (E₀ K₀ C₀ accuracy : ℝ)
    (b₀ cGrid u T C : ℝ)
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (point : ∀ v, (I₁ ⊕ T₂) → receiveField K p v₀ v)
    (τ : ℂ) (U₀ : Matrix (I₁ ⊕ T₂) (I₁ ⊕ T₂) ℂ) (v₁ : (I₁ ⊕ T₂) → ℂ)
    (σ₀ : K →ₐ[ℚ] ℂ) : Prop :=
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let G := Multiplicative (Fin d → ZMod N)
    let scale := (m:ℝ)*(D:ℝ)^(2*exponent d k)
    let sz := ⌊scale*R^cGrid⌋₊+1
    let places := primesOverFinset v₀ (𝓞 K)
    let Kv := receiveField K p v₀
    let embed := fun v => algebraMap K (Kv v)
    let I := JetIndex d J₀ × G
    let Ω := (Fin k × β) × BoundedFrequency d m
    let limit := scale*R^(b₀-1)
    ∀ target : Prop, (∀ [NeZero N] [Nonempty β], ∀ (W : Type) [Fintype W] [DecidableEq W]
    (e₀ : G ≃ W) (shift : Ideal (𝓞 K) → Equiv.Perm W)
    (a : Ω → W → (Fin d → ℕ) → K)
    (P : Ω → W → (Fin d → ℕ) → MvPolynomial (I₁ ⊕ T₂) K)
    (cut : ℕ) (hN : ¬p ∣ N)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrad : r^(p-1) ≤ (p:ℝ)⁻¹)
    (hu : ∀ v i, ‖point v (.inr i)‖ ≤ r/2) (row : W → ℕ)
    (ζ y₀ : W → T₂ → Kˣ) (hζ : ∀ y i, (ζ y i : K)^N = 1)
    (hy : ∀ v y i, embed v (y₀ y i : K) =
      NormedSpace.exp (((row (shift v.val y) : Kv v) / N) * point v (.inr i)) * embed v (ζ (shift v.val y) i : K))
    (χ : Ω → T₂ → ℤ) (t₀ : Fin d) (weights : Ω → Fin d → ℤ)
    (proj trim : Matrix (JetIndex d J₀ × W) (JetIndex d J₀ × W) K)
    (except : ↥places → Ω → Finset W) (deleted D₁ : ℕ)
    (H cost A B ε H₁ H₃ A₁ : ℝ) (hBr : 1 ≤ B*r) (hweights : ∀ u i, |(weights u i : ℝ)| ≤ A₁)
    (hc : J₀ ≤ cut) (hB : 1 ≤ B) (hrw : ∀ y, row y ≤ N) (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A₁)
    (hD : D₁+(cut+J₀*1) ≤ ⌊scale*R^b₀⌋₊) (herr : max (ε*B^J₀) (A*((1/2:ℝ)^(cut+1)*B^J₀)) ≤ (2:ℝ)^(-40*scale))
    (hp : ∀ u y j, (∑ i, j i) ≤ J₀ → (P u y j).totalDegree ≤ D₁)
    (hbad : ∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted)
    (hH : 0 ≤ H) (hlim : H ≤ limit) (hcost : cost ≤ limit),
    let w := fun u (_ : W) i => (weights u i : K)
    let W₁ := fun u (y : W) => markedWeight I₁ (χ u) t₀ (w u y)
    let b := fun u y => torusJet (y₀ y) (χ u) (w u y)
    let Q := fun u y j => correctedTorusJet I₁ (row y) N (ζ y) (χ u) t₀ (W₁ u y) cut j
    let Y := JetIndex d J₀ × W
    let π₀ := fun v => productPerm d J₀ (shift v)
    let Z := fun u => productJet J₀ (fun y => Q484.Mixed.jetConvolution (a u y) (b u y))
    let raw := fun u => productJet J₀ (fun y => Q484.Mixed.jetConvolution (P u y) (Q u y))
    let φ := fun v => (MvPolynomial.eval (point v)).comp (MvPolynomial.map (embed v))
    let sample := fun (v : ↥places) u => ((waveShear (π₀ v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))
    (∀ v u y, y ∉ except v u → ∀ j, (∑ i, j i) ≤ J₀ →
      ‖embed v (a u y j) - φ v (P u (shift v.val y) j)‖ ≤ ε ∧
      ‖φ v (P u (shift v.val y) j)‖ ≤ A) →
    (∀ v u i j, ‖embed v ((Z u * proj) i j)‖ ≤ (2:ℝ)^H) →
    (∀ u (σ : K →+* ℂ) i j d,
      ‖σ (((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial (I₁ ⊕ T₂) K) : Matrix Y Y (MvPolynomial (I₁ ⊕ T₂) K)) i j).coeff d)‖ ≤ (2:ℝ)^limit) →
    (jointEnvelope (K := K) (fun z => ∃ u i j d,
      ((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial (I₁ ⊕ T₂) K) : Matrix Y Y (MvPolynomial (I₁ ⊕ T₂) K)) i j).coeff d = z) cost ∨
    (jointEnvelope (K := K) (fun z => ∃ u y j, (∑ i, j i) ≤ J₀ ∧ ∃ m, (P u y j).coeff m = z) H₁ ∧
    jointEnvelope (K := K) (fun z => ∃ i j, trim i j = z) H₃ ∧
    H₁ + ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 A₁)) +
        (Real.log (J₀.factorial : ℝ) + J₀ * Real.log (max 1 A₁)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I₁ ⊕ T₂)) +
        (J₀ * (Real.log (max 1 A₁) + Real.log (2 * ((1 : ℝ) + 1) ^ Fintype.card (I₁ ⊕ T₂))) + Real.log (J₀.factorial : ℝ)) +
        Real.log (((Fintype.card (JetIndex d (J₀+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I₁ ⊕ T₂))) + Real.log (((Fintype.card (JetIndex d (J₀+1)) : ℝ) + 1) *
      ((D₁ : ℝ) + 1) ^ Fintype.card (I₁ ⊕ T₂)) + H₃ + Real.log ((Fintype.card Y : ℝ) + 1) ≤ cost)) →
    (∀ v u i j, ‖(sample v u * (waveShear (π₀ v.val) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H) →
    let e := Equiv.prodCongr (Equiv.refl (JetIndex d J₀)) e₀
    let left := fun r w => (Z (r,w) * proj).submatrix e e
    ∀ (bad : ℕ) (hbad₀ : ((bad + (1-proj).rank : ℕ):ℝ) ≤ C*(R^30)⁻¹*Fintype.card I)
    (hleft : ∀ r w, ∃ L' E' : Matrix I I ℂ,
      ((Z (r,w)).submatrix e e).map σ₀.toRingHom =
        autoFrequency N (fun _ : Fin k => mixedPeriod ιe τ U₀ v₁) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)))
    (hjoint : jointEnvelope (K := K) (fun z => ∃ r w i j, left r w i j = z)
      ((m:ℝ)*R^u*Real.log 2))
    (hsize : ∀ r w (σ : K →+* ℂ) i j, ‖σ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u))
    (hZ : ∀ v r w i j, ‖embed v (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u))
    (ℓ a₀ a₁ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ R)
    (hn : ℓ * ⌊R⌋₊^40 ≤ N) (hK : (2:ℝ)^30*a₀ + 2^30*a₁ ≤ K₀)
    (hb : (deleted + (1-proj).rank + 2*(1-trim).rank)*⌊R⌋₊^31 ≤ a₁ * Fintype.card I)
    (hside : (3 * (ℓ * ⌊R⌋₊^40) : ℕ) ≤ scale*R^C₀)
    (hm : ℓ ≤ m^2) (hcount : 2*d+2 ≤ a₀)
    (node : ∀ v ∈ places, ∀ (i : (I₁ ⊕ T₂) → Fin sz) (φ : K →ₐ[L] ℂ),
      let x := fun a => ((i a).val : ℤ)
      let M := fun _ : Fin k =>
        ((periodDiagonal τ U₀ * jetMatrix (fun a => (x a : ℂ))).submatrix ιe ιe)ᵀ
      ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
    (∀ (r : Fin k × β) (u : BoundedFrequency d m),
      AnalyticRow J₀ m ℓ ⌊R⌋₊ φ.toRingHom (fun a => (x a : K)) g (M r.1) e₀ (shift v)
        (P (r,u)) row ζ (χ (r,u)) t₀ (w (r,u) (e₀ 1)) cut
        ((2:ℝ)^(-(scale*R^(max (E₀+3) accuracy + 4)))) (2^(scale*R^C₀)))), target) → target
end Q484.CompareFull
