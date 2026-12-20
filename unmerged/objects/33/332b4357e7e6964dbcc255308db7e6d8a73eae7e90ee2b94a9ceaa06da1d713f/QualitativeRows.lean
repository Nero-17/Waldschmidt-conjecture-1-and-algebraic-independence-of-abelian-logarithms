import Q484.CompareFull.MixedReceive
import Q484.MixedFull.JetRowCosts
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
def QualitativeRows (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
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
    ∀ target : Prop, (∀ [NeZero N] [Nonempty β], ∀ (W : Type) [Fintype W] [DecidableEq W] [AddCommGroup W]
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
    (except : ↥places → Ω → Finset W) (deleted D₁ : ℕ)
    (H cost A B ε A₁ : ℝ) (hBr : 1 ≤ B*r) (hweights : ∀ u i, |(weights u i : ℝ)| ≤ A₁)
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
    let e := Equiv.prodCongr (Equiv.refl (JetIndex d J₀)) e₀
    ∀ (bad c s : ℕ) (old δ : ℝ)
    (hbad₀ : (bad:ℝ) ≤ old*(R^30)⁻¹*Fintype.card I)
    (hC : 2*(c:ℝ) ≤ (C-old)*R)
    (hdel : (deleted:ℝ)*R^31 ≤ (Fintype.card I:ℝ)*δ)
    (hleft : ∀ r w, ∃ L' E' : Matrix I I ℂ,
      ((Z (r,w)).submatrix e e).map σ₀.toRingHom =
        autoFrequency N (fun _ : Fin k => mixedPeriod ιe τ U₀ v₁) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)))
    (trueRow : jetRowCosts p v₀ J₀
      (fun u y j (_ : Unit) => Q484.Mixed.jetConvolution (a u y) (b u y) j)
      R c ((m:ℝ)*R^u*Real.log 2) (min H ((m:ℝ)*R^u)) ((m:ℝ)*R^u))
    (polyRow : jetRowCosts p v₀ J₀
      (fun u y j d => (Q484.Mixed.jetConvolution (P u y) (Q u y) j).coeff d)
      R s cost H limit)
    (ℓ a₀ a₁ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ R)
    (hn : ℓ * ⌊R⌋₊^40 ≤ N) (hK : (2:ℝ)^30*a₀ + 2^30*a₁ ≤ K₀)
    (hb : δ + 2*(c:ℝ) + 4*(s:ℝ) ≤ (a₁:ℝ))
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

private theorem finiteFreq (d m : ℕ) : Finite (BoundedFrequency d m) := by
  let f : BoundedFrequency d m → Fin d → Fin (2*m+1) :=
    fun x i => ⟨(x.val i + (m:ℤ)).toNat, by have := x.property i; omega⟩
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  funext i
  have hx := x.property i
  have hy := y.property i
  have he' : (x.val i + (m:ℤ)).toNat = (y.val i + (m:ℤ)).toNat :=
    congrArg Fin.val (congrFun he i)
  omega

theorem qualitativeOfRows (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (m D k d p : ℕ) [Fact p.Prime] (ιe : Fin d ≃ Letter (I₁ ⊕ T₂)) (E₀ K₀ C₀ accuracy : ℝ)
    (b₀ cGrid u T C : ℝ)
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (point : ∀ v, (I₁ ⊕ T₂) → receiveField K p v₀ v)
    (τ : ℂ) (U₀ : Matrix (I₁ ⊕ T₂) (I₁ ⊕ T₂) ℂ) (v₁ : (I₁ ⊕ T₂) → ℂ)
    (σ₀ : K →ₐ[ℚ] ℂ)
    (fw : complexBallApproximation K)
    (hx : ∀ v i, ‖point v i‖ ≤ 1)
    (rows : QualitativeRows L m D k d p ιe E₀ K₀ C₀ accuracy b₀ cGrid u T C K v₀ point τ U₀ v₁ σ₀) :
    QualitativeReceive L m D k d p ιe E₀ K₀ C₀ accuracy b₀ cGrid u T C K v₀ point τ U₀ v₁ σ₀ := by
  unfold QualitativeReceive
  intro N β R J₀ G scale sz places Kv embed I Ω limit target run
  apply rows target
  intro nz nb W ft de ag e₀ shift a P cut hN rad hr hr1 hrad hu row ζ y₀ hζ hy χ t₀ weights
    except deleted D₁ H cost A B ε A₁ hBr hweights hc hB hrw hχ hD herr hp hbad hH hlim hcost
    w W₁ b Q Y π₀ Z raw φ sample ha e bad c s old δ hbad₀ hC hdel hleft trueRow polyRow
    ℓ a₀ a₁ hl hs hn hK hb hside hm hcount node
  have hR : 0 < R := zero_lt_one.trans_le hs
  let : Finite (BoundedFrequency d m) := finiteFreq d m
  let : Fintype (BoundedFrequency d m) := Fintype.ofFinite _
  obtain ⟨proj,hp₀,hjoint,hfin,hsize⟩ :=
    physicalJetCosts p v₀ fw hR.le (fun u y => Q484.Mixed.jetConvolution (a u y) (b u y)) trueRow
  obtain ⟨trim,ht₀,henv,hcoef,harch⟩ :=
    polynomialJetCosts p v₀ fw hR.le (fun u y => Q484.Mixed.jetConvolution (P u y) (Q u y)) polyRow
  have hcard : Fintype.card Y = Fintype.card I := (Fintype.card_congr e).symm
  rw [hcard] at hp₀ ht₀
  have hbad₁ := (commonCorrBudget hR hbad₀ hp₀ (le_refl (2*c)) hC).1
  have haux : δ + 2*(c:ℝ) ≤ ((δ + 2*(c:ℝ))/R)*R := le_of_eq (div_mul_cancel₀ _ hR.ne').symm
  have hrank := (commonRankBudget hR hdel hp₀ ht₀ hb haux).1
  refine run W e₀ shift a P cut hN rad hr hr1 hrad hu row ζ y₀ hζ hy χ t₀ weights
    proj trim except deleted D₁ H cost A B ε 0 0 A₁ hBr hweights hc hB hrw hχ hD herr hp hbad hH hlim hcost
    ha ?_ (fun u σ => harch σ u) (Or.inl henv) ?_ bad hbad₁ hleft ?_ ?_ ?_ ℓ a₀ a₁ hl hs hn hK hrank hside hm hcount node
  · intro v u i j
    exact (hfin v u i j).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (min_le_left _ _))
  · intro v u i j
    exact trimSample_unit (embed v) (point v) (π₀ v.val) (raw u) trim (by positivity)
      (hx v) (hcoef v u) i j
  · refine hjoint.mono ?_ le_rfl
    rintro z ⟨r,w,i,j,h⟩
    exact ⟨(r,w),e i,e j,h⟩
  · exact fun r w σ i j => hsize σ (r,w) (e i) (e j)
  · intro v r w i j
    exact (hfin v (r,w) (e i) (e j)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (min_le_right _ _))

#print axioms qualitativeOfRows
end Q484.CompareFull

