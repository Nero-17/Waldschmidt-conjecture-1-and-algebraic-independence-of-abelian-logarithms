import Q484.OneEquation.IntegerSites
import Q484.Scales.LogScale
import Q484.OneEquation.GridSupply
import Q484.MixedSlots.ThreeGridRepresentatives
import Q484.CompareFull.PolyGrid
import Q484.CompareFull.WeightedImage
namespace Q484.MixedSlots
open Q484.OneEquation
open Q484.CompareFull
open scoped Matrix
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
set_option linter.unusedVariables false in
theorem threeGridConsecutive (L : Type) [Field L] [NumberField L] [Algebra L ℂ] (imag : L)
    (M : ℕ → ℕ) (D : ℕ → ℕ) (k d p e₁ power : ℕ) (E₀ z K₀ C₀ ηWeight accuracy : ℝ)
    (b₀ cGrid : ℝ) (a c₀ : ℕ) (u T A C : ℝ) {Vars : Type} [Fintype Vars] [DecidableEq Vars]
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
    (tangent : Matrix (Fin d) (Fin d) ℂ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L) (himag : imag^2 = -1)
    (scaleM : PaperScale M D) (hη : 0 < ηWeight) :
    ∀ᶠ i₀ in atTop, ∀ S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)),
    ( ∀ result : Prop, (
    let m := M i₀
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let slots := k*(⌈X m^3⌉₊*d)
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let W₀ := Fin k × β → JetIndex d J₀
    ∀ [NeZero N] [Nonempty β] {G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (σ₀ : K →ₐ[ℚ] ℂ)
    (hindex : S.index = m)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (idx : Fin slots ≃ Fin k × β × Fin d)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1)
    (h₀ : (Fin k → Fin d) → K) (hsampled : sampledBounds (globalFullTransform U (fun j => σ₀ (h₀ j))) m a N S)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    {B b : ℝ} (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 1 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hU : ∀ a i j, ‖U a i j‖ ≤ B) (hV : ∀ a i j, ‖V a i j‖ ≤ B)
    (hd₀ : ∀ j, (c₀:K)*h₀ j ∈ (integralClosure ℤ K).toSubring)
    (ha₀ : ∀ ψ : K →+* ℂ, ∀ j, ‖ψ (h₀ j)‖ ≤ b)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom χ q hq (fun a => U a.1) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T))),
    let S' := S.map (targetEquiv N (Equiv.refl (Fin k → Fin d))).toAddMonoidHom
    let P := allowedLabels β (S' : Set ((Fin k → Fin d) → ZMod N))
    let T₁ := RetainedBox full m J
    let right := jetRight χ q full J J₀ (movingDirection β h₀) ζ P m
    let single := singleLetters T₁ (Subtype P) left right
    ∀ (den : Ideal (𝓞 K)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*R^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den (left r w i j))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let I := Subtype P × ((T₁ × (Fin k × β → G)) × W₀)
    let scale := (m:ℝ)*(D i₀)^(2*exponent d k)
    let radius := smoothR m
    let sz := ⌊scale*radius^cGrid⌋₊+1
    ∀ (d₁ : ℕ)
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i₀:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation K)
    (places : Finset (Ideal (𝓞 K)))
    (hnePlaces : places.Nonempty) (hs : ∀ v ∈ places, v.IsMaximal)
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
    (embed : ∀ v, K →+* Kv v) (hdense : ∀ v, DenseRange (embed v))
    [∀ v, IsUltrametricDist (Kv v)]
    (prime : ↥places → HeightOneSpectrum (𝓞 K)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation K x ≤ 1)
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : K)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 K, ‖embed v (algebraMap (𝓞 K) K z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 K, z ∉ v.val → ‖embed v (algebraMap (𝓞 K) K z)‖ = 1)
    (w : ℝ) (hw₀ : (D i₀:ℝ)^(-exponent d k) ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ K : ℝ))
    (poly : Ideal (𝓞 K) → Fin k × β → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (deg : ℕ) (htensor : ∀ j, (MvPolynomial.map (algebraMap L K) (tensor j)).totalDegree ≤ deg)
    (hbudget : (J + full.card*(m-1))*deg ≤ d₁)
    (hdegree : (d₁:ℝ) ≤ scale * radius^b₀)
    (degree : ∀ v ∈ places, ∀ r w i j, (poly v r w i j).totalDegree ≤ d₁)
    (point : ∀ v, Vars → Kv v)
    (hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*radius^u))
    (he : ∀ v r w a b, ‖embed v (left r w a b) -
      MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (poly v.val r w a b))‖ ≤
      (2:ℝ)^(-30*scale)),
    let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
    let h₁ := fun (v : Ideal (𝓞 K)) (i : Vars → Fin sz) j => MvPolynomial.eval (fun a => (((i a).val : ℤ) : K)) (tens j)
    let left₁ := fun (v : Ideal (𝓞 K)) (i : Vars → Fin sz) r w =>
      (poly v r w).map (MvPolynomial.eval (fun a => (((i a).val : ℤ) : K)))
    ∀ (htrue : ∀ v j, MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (tens j)) =
      embed v (h₀ j))
    (hd₁ : ∀ v ∈ places, ∀ i j, (c₀:K)*h₁ v i j ∈ (integralClosure ℤ K).toSubring)
    (ha₁ : ∀ v ∈ places, ∀ i (ψ : K →+* ℂ) j, ‖ψ (h₁ v i j)‖ ≤ b)
    (hsample : ∀ v ∈ places, ∀ i, ∃ J' : Ideal (𝓞 K), J' ≠ ⊥ ∧
      normalizedLogNorm J' ≤ scale*radius^(z-1)*Real.log 2 ∧
      (∀ r w x y, IdealClears J' (left₁ v i r w x y)) ∧
      ∀ r w (τ : K →+* ℂ) x y, ‖τ (left₁ v i r w x y)‖ ≤ (2:ℝ)^(scale*radius^(z-1)))
    (node : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (ψ : K →ₐ[L] ℂ),
      let φ := ψ.restrictScalars ℚ
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (M i₀^k)))ˣ),
        let x := fun a => ((i a).val : ℤ)
        let U := fun _ : Fin k =>
          (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
        let y := weightedSampleDirection φ tensor x U
        LocalModel (D i₀ : ℝ) E₀ (some accuracy) power K₀ C₀ g y
          φ.toRingHom q χ (h₁ v i) ζ (left₁ v i)), result) → result) →
    GridSupply L imag M (fun i => (D i : ℝ)) k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy b₀ cGrid a c₀ u T A C i₀
      S matrix tangent tensor 3 := by
  filter_upwards [integerSites scaleM d k cGrid,
      ((tendsto_rpow_atTop hη).comp (smooth_top.comp scaleM.m_top)).eventually
        (eventually_ge_atTop (Module.finrank ℚ L : ℝ))] with i₀ hsites hweight
  intro S provide result receive
  apply provide result
  intro m N β R J₀ J slots P₁ full nz nb G K _ _ _ _ _ _ _
    σ₀ hindex q hq χ hχ hqmul hχmul idx U V hDM h₀ hsampled ζ hζ hroot
    B b hB hB' hb hb' hU hV hd₀ ha₀ left bad hbad hleft
    den hne hlog hden hsize scale' radius sz d₁ hfield fw places hnePlaces
    hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    poly deg htensor hbudget hdegree degree point hZ he tens h₁ left₁ htrue hd₁ ha₁ hsample node
  have hbase : radius ^ (-ηWeight) * (Module.finrank ℚ L : ℝ) ≤ 2 := by
    have hr : 0 < radius := smoothR_pos _
    rw [Real.rpow_neg hr.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr _)]
    calc
      _ ≤ radius ^ ηWeight := hweight
      _ ≤ radius ^ ηWeight * 2 := by linarith [Real.rpow_pos_of_pos hr ηWeight]
  let grid := fun (_ : Ideal (𝓞 K)) (_ : Vars) (i : Fin sz) => (i.val : ℤ)
  let reps := Finset.univ.image (fun φ : K →ₐ[L] ℂ => φ.restrictScalars ℚ)
  obtain ⟨sep,weight,extn,_⟩ := threeGridRepresentatives (K := K) imag himag hbase
    (fun _ => True) (fun _ => trivial)
  refine receive σ₀ hindex q hq χ hχ hqmul hχmul idx U V hDM h₀ hsampled ζ hζ hroot
    hB hB' hb hb' hU hV hd₀ ha₀ left hbad hleft den hne hlog hden hsize d₁ hfield fw
    places hnePlaces hs₁ Kv embed hdense prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    (fun _ _ => reps) (fun _ _ _ => sep) (fun _ _ _ => weight)
    poly deg htensor hbudget grid (fun _ _ _ => hsites.2.1) hdegree degree point hZ he htrue hd₁ ha₁ hsample
    (fun _ _ _ => hsites.2.2)
    (fun _ _ _ => extn) ?_
  intro v hv i φ hφ
  obtain ⟨ψ,_,rfl⟩ := Finset.mem_image.mp hφ
  exact node v hv i ψ

#print axioms threeGridConsecutive
end Q484.MixedSlots