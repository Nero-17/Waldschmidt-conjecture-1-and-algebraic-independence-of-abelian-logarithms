import Q484.MixedFull.QualitativeRows
import Q484.QuantFull.CopyCosts
import Q484.QuantFull.ReceivingLeft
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

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 30000000
open Q484.PositiveSection
open Q484.OneEquation
open scoped Matrix
set_option linter.unusedVariables false
open Q484.Division Q484.Local
open Q484.Mixed
open Q484.ChartPhysical Q484.FourierCut Q484.Arch
variable {I₁ T₂ : Type} [Fintype I₁] [Fintype T₂] [DecidableEq I₁] [DecidableEq T₂]
def simpleQualitativeStatement (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (m D k d p : ℕ) [Fact p.Prime] (ιe : Fin d ≃ Letter (I₁ ⊕ T₂)) (E₀ K₀ C₀ accuracy : ℝ)
    (b₀ cGrid u T C : ℝ)
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (point : ∀ v, (I₁ ⊕ T₂) → receiveField K p v₀ v)
    (τ : ℂ) (U₀ : Matrix (I₁ ⊕ T₂) (I₁ ⊕ T₂) ℂ) (v₁ : (I₁ ⊕ T₂) → ℂ)
    (σ₀ : K →ₐ[ℚ] ℂ) [NeZero (m^k)] [Nonempty (Fin ⌈X m^3⌉₊)]
    (root : K) (hroot : root ^ (m^k) = 1)
    (hroot' : σ₀ root = ZMod.stdAddChar (1 : ZMod (m^k))) : Prop :=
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
    let Ω := BoundedFrequency d m
    let W := FullGrid (I₁ ⊕ T₂) N
    let e₀ := mixedOrder ιe N
    let limit := scale*R^(b₀-1)
    ∀ (shift : Ideal (𝓞 K) → Equiv.Perm W)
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
    (except : ↥places → Ω → Finset W) (D₁ : ℕ)
    (H cost A B ε A₁ : ℝ) (hBr : 1 ≤ B*r) (hweights : ∀ u i, |(weights u i : ℝ)| ≤ A₁)
    (hc : J₀ ≤ cut) (hB : 1 ≤ B) (hrw : ∀ y, row y ≤ N) (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A₁)
    (hD : D₁+(cut+J₀*1) ≤ ⌊scale*R^b₀⌋₊) (herr : max (ε*B^J₀) (A*((1/2:ℝ)^(cut+1)*B^J₀)) ≤ (2:ℝ)^(-40*scale))
    (hp : ∀ u y j, (∑ i, j i) ≤ J₀ → (P u y j).totalDegree ≤ D₁)
    (hbad : ∀ v u, (except v u).card * ⌊R⌋₊^40 ≤ Fintype.card W)
    (hH : 0 ≤ H) (hlim : H ≤ limit) (hcost : cost ≤ limit),
    let w := fun u (_ : W) i => (weights u i : K)
    let W₁ := fun u (y : W) => markedWeight I₁ (χ u) t₀ (w u y)
    let b := fun u y => torusJet (y₀ y) (χ u) (w u y)
    let Q := fun u y j => correctedTorusJet I₁ (row y) N (ζ y) (χ u) t₀ (W₁ u y) cut j
    let φ := fun v => (MvPolynomial.eval (point v)).comp (MvPolynomial.map (embed v))
    (∀ v u y, y ∉ except v u → ∀ j, (∑ i, j i) ≤ J₀ →
      ‖embed v (a u y j) - φ v (P u (shift v.val y) j)‖ ≤ ε ∧
      ‖φ v (P u (shift v.val y) j)‖ ≤ A) →
    ∀ (bad : Finset W) (c s : ℕ)
    (hR : 2^40 ≤ R) (hbad₀ : bad.card * ⌊R⌋₊^40 ≤ Fintype.card W)
    (hC : 2*(c:ℝ) ≤ (C-1)*R)
    (hrow : ∀ u, ∀ y ∉ bad, ∀ j, (∑ i, j i) < J₀ →
      ‖σ₀ (Q484.Mixed.jetConvolution (a u y) (b u y) j) - mixedMode ιe (mixedPeriod ιe τ U₀ v₁) u y j‖ ≤
        (2:ℝ)^(-((m:ℝ)*R^T)))
    (trueRow : jetRowCosts p v₀ J₀
      (fun u y j (_ : Unit) => Q484.Mixed.jetConvolution (a u y) (b u y) j)
      R c ((m:ℝ)*R^u*Real.log 2) (min H ((m:ℝ)*R^u)) ((m:ℝ)*R^u))
    (polyRow : jetRowCosts p v₀ J₀
      (fun u y j d => (Q484.Mixed.jetConvolution (P u y) (Q u y) j).coeff d)
      R s cost H limit)
    (ℓ a₀ a₁ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ R)
    (hn : ℓ * ⌊R⌋₊^40 ≤ N) (hK : (2:ℝ)^30*a₀ + 2^30*a₁ ≤ K₀)
    (hb : 1 + 2*(c:ℝ) + 4*(s:ℝ) ≤ (a₁:ℝ))
    (hside : (3 * (ℓ * ⌊R⌋₊^40) : ℕ) ≤ scale*R^C₀)
    (hm : ℓ ≤ m^2) (hcount : 2*d+2 ≤ a₀)
    (node : ∀ v ∈ places, ∀ (i : (I₁ ⊕ T₂) → Fin sz) (φ : K →ₐ[L] ℂ),
      let x := fun a => ((i a).val : ℤ)
      let M := fun _ : Fin k =>
        ((periodDiagonal τ U₀ * jetMatrix (fun a => (x a : ℂ))).submatrix ιe ιe)ᵀ
      ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
    (∀ (r : Fin k × β) (u : BoundedFrequency d m),
      AnalyticRow J₀ m ℓ ⌊R⌋₊ φ.toRingHom (fun a => (x a : K)) g (M r.1) e₀ (shift v)
        (P u) row ζ (χ u) t₀ (w u (e₀ 1)) cut
        ((2:ℝ)^(-(scale*R^(max (E₀+3) accuracy + 4)))) (2^(scale*R^C₀)))), QualitativeRows L m D k d p ιe E₀ K₀ C₀ accuracy b₀ cGrid u T C K v₀ point τ U₀ v₁ σ₀

theorem simpleQualitativeRows (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (m D k d p : ℕ) [Fact p.Prime] (ιe : Fin d ≃ Letter (I₁ ⊕ T₂)) (E₀ K₀ C₀ accuracy : ℝ)
    (b₀ cGrid u T C : ℝ)
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (point : ∀ v, (I₁ ⊕ T₂) → receiveField K p v₀ v)
    (τ : ℂ) (U₀ : Matrix (I₁ ⊕ T₂) (I₁ ⊕ T₂) ℂ) (v₁ : (I₁ ⊕ T₂) → ℂ)
    (σ₀ : K →ₐ[ℚ] ℂ) [NeZero (m^k)] [Nonempty (Fin ⌈X m^3⌉₊)]
    (root : K) (hroot : root ^ (m^k) = 1)
    (hroot' : σ₀ root = ZMod.stdAddChar (1 : ZMod (m^k))) :
    simpleQualitativeStatement L m D k d p ιe E₀ K₀ C₀ accuracy b₀ cGrid u T C K v₀ point τ U₀ v₁ σ₀ root hroot hroot' := by
  unfold simpleQualitativeStatement
  intro N β R J₀ G scale sz places Kv embed Ω W e₀ limit shift a P cut hN rad hr hr1 hrad hu row ζ y₀
    hζ hy χ t₀ weights except D₁ H cost A B ε A₁ hBr hweights hc hB hrw hχ hD herr hp hbad hH hlim hcost
    w W₁ b Q φ ha bad c s hR hbad₀ hC hrow trueRow polyRow ℓ a₀ a₁ hl hs hn hK hb hside hm hcount node
  obtain ⟨hbad',hbad₀',hdel⟩ := receivingDeleted (JetIndex d J₀) e₀ bad except hR hbad₀ hbad
  unfold QualitativeRows
  intro N₁ β₁ R₁ J₁ G₁ scale₁ sz₁ places₁ Kv₁ embed₁ I₁ Ω₁ limit₁ goal run
  have left := receivingLeft (k:=k) (β:=β) (J:=J₀) ιe (mixedPeriod ιe τ U₀ v₁) σ₀ root hroot'
    hroot (fun u y => Q484.Mixed.jetConvolution (a u y) (b u y)) bad (by positivity : 0 ≤ (2:ℝ)^(-((m:ℝ)*R^T))) hrow
  exact run W e₀ shift (fun z => a z.2) (fun z => P z.2) cut hN rad hr hr1 hrad hu row ζ y₀ hζ hy
    (fun z => χ z.2) t₀ (fun z => weights z.2) (fun v z => except v z.2) _ D₁ H cost A B ε A₁ hBr
    (fun z => hweights z.2) hc hB hrw (fun z => hχ z.2) hD herr (fun z => hp z.2)
    (fun v z => hbad' v z.2) hH hlim hcost (fun v z => ha v z.2) _ c s 1 1 hbad₀' hC hdel left
    (trueRow.copySnd (Fin k × β)) (polyRow.copySnd (Fin k × β)) ℓ a₀ a₁ hl hs hn hK hb hside hm hcount node

#print axioms simpleQualitativeRows
end Q484.CompareFull
