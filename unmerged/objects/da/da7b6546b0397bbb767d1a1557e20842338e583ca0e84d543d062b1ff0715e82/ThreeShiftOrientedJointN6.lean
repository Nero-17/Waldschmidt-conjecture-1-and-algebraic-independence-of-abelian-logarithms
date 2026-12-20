import Q484.MixedSlots.ThreeShiftScaledJointN6
attribute [local instance] Q484.MixedSlots.jetAdditive
namespace Q484.MixedSlots
open Q484.Mixed Q484.Local
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

variable {k d m : ℕ}






open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

open Filter
open Q484.Local Q484.AddChange NumberField IsDedekindDomain Q484.Division
open Q484.QuantTheta
theorem threeShiftOrientedJointN6 {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    (base : (Fin k → Fin d) → L) (Y₀ : Matrix (Fin d) (Fin d) ℂ) (hdet : Y₀.det ≠ 0) :
    ∃ c₀ : ℕ, 0 < c₀ ∧ ∀ (A : ℝ) (power : ℕ), 0 < A → 0 < power →
    ∀ {size deg : ℕ → ℕ}, PaperScale size deg → 2 ≤ k → 0 ≤ exponent d k →
    ∀ (η : ℝ) (c : ℕ), 0 ≤ η →
    ∀ᶠ i in atTop,
    let m := size i
    let D := (deg i : ℝ)
    let ℓ := ⌈precision (exponent d k) m (deg i) * (smoothR m)^η⌉₊
    ∀ [NeZero (m^k)] {F : Type} [Field F] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F] [Nonempty (Fin ⌈(X m)^3⌉₊)]
    (e₁ : ℕ) (imag : L) (himag : imag^2 = -1)
    (degBound : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^e₁)
    (emb : F →ₐ[L] ℂ) (oriented : emb (algebraMap L F imag) = Complex.I)
    (roots : ∀ [NeZero (m^k)], ∃ ζ : F, emb ζ = ZMod.stdAddChar (1 : ZMod (m^k)) ∧ ζ ^ (m^k) = 1),
    let σ := emb.restrictScalars ℚ
    ∃ ζ : F, σ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) ∧ ζ ^ (m^k) = 1 ∧
    σ (algebraMap L F imag) = Complex.I ∧
    ∀ (E C₀ u T : ℝ) (hC : η + 41 ≤ C₀)
    (g : (F ≃ₐ[L] F) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 L)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (values : ((Fin k × (Fin ⌈(X m)^3⌉₊))) × BoundedFrequency d m → (Multiplicative (Fin d → ZMod (m^k))) → (Fin d → ℕ) → F)
    (bad : ℕ)
    (hdeleted : (bad:ℝ)*(smoothR m)^31 ≤ Fintype.card ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))))
    (good : ∀ (χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : ((Fin k × (Fin ⌈(X m)^3⌉₊)))) (w : BoundedFrequency d m), ∃ rows : Finset ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))),
      rows.card ≤ bad ∧ ∀ i ∉ rows, ∀ j,
      ‖((productJet (jetOrder m) (values (r,w))).map σ.toRingHom) i j - (frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ
        divisionQ_bijective (fun _ => Y₀.transpose) (jetOrder m) r w) i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T)))
    (fw : Q484.Local.complexBallApproximation F)
    (a : ℕ)
    (sample : Finset (Multiplicative (Fin d → ZMod (m^k)))) (p : ℕ) (exc : FinitePlace F → Finset (Multiplicative (Fin d → ZMod (m^k))))
    (bad' : InfinitePlace F → Finset (Multiplicative (Fin d → ZMod (m^k)))) (H : ℝ)
    (recvHeight aMax : ℝ)
    (rowDen : (Multiplicative (Fin d → ZMod (m^k))) → Ideal (𝓞 F)) (jointDen : Ideal (𝓞 F))
    (r : (Multiplicative (Fin d → ZMod (m^k))) → InfinitePlace F → ℝ) (s : InfinitePlace F → ℝ)
    (hrowDen : ∀ y, rowDen y ≠ ⊥) (hjointDen : jointDen ≠ ⊥)
    (hclear : ∀ u y (k : Fin d → ℕ), (∑ j,k j) ≤ (jetOrder m) →  IdealClears (rowDen y) (values u y k))
    (hr : ∀ y v, 0 ≤ r y v) (hsp : ∀ v, 0 ≤ s v)
    (hallrow : ∀ (v : InfinitePlace F) u y (k : Fin d → ℕ), (∑ j,k j) ≤ (jetOrder m) → 
      ‖v.embedding (values u y k)‖ ≤ Real.exp (r y v))
    (hgood : ∀ (v : InfinitePlace F) u y, y ∉ bad' v → ∀ (k : Fin d → ℕ), (∑ j,k j) ≤ (jetOrder m) → 
      ‖v.embedding (values u y k)‖ ≤ Real.exp (s v))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ exc v → ∀ n : ℕ,
      rowDen y ≤ v.maximalIdeal.asIdeal ^ n → jointDen ≤ v.maximalIdeal.asIdeal ^ n)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) u y, y ∉ exc v.val →
      ∀ (k : Fin d → ℕ), (∑ j,k j) ≤ (jetOrder m) → 
      ‖algebraMap F (receiveField F prime place ((receivingIndex F place).symm v)) (values u y k)‖ ≤
        (2:ℝ)^recvHeight)
    (hcost : ∀ y, normalizedLogNorm (rowDen y) + coefficientCost ∅ (fun _ => 0) (r y) ≤ H)
    (sparse : sample.Nonempty ∧ p^2 ≤ sample.card ∧ (smoothR m)^31 ≤ (p:ℝ) ∧
      (∀ l (x : Multiplicative (Fin d → ZMod (m^k))), (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ l (x : Multiplicative (Fin d → ZMod (m^k))), (sample.filter fun y => x+y ∈ bad' l).card ≤ c))
    (hH : 0 ≤ H) (hrecv : 0 ≤ recvHeight) (ha : 0 ≤ aMax)
    (hmax : ∀ v, s v / Real.log 2 ≤ aMax),
    let Z := (m:ℝ)*(smoothR m)^u/4
    1 ≤ Z →
    ballThreshold F + sample.card * H ≤ (Z-1)*Real.log 2 →
    (normalizedLogNorm jointDen + coefficientCost ∅ (fun _ => 0) s) / Real.log 2 + recvHeight ≤ Z →
    recvHeight ≤ Z → aMax ≤ Z →
    1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ Z →
    Real.log ((sample.card.factorial : ℝ)^c) / Real.log 2 ≤ Z →
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d k)
    (∀ γ : F ≃ₐ[L] F, γ ≠ 1 →
      let τ := (orbitEmbedding σ γ).toRingHom
      ∀ r w,
      let basis := signedColumns (jetOrder m) (fun x : (Multiplicative (Fin d → ZMod (m^k))) => gridPoint (residuePoint ((g γ).val.mulVec x.toAdd)))
        (symbolDirections Y₀.transpose) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix ((JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))) ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ℂ) (err : Matrix ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ℂ) (block Z : Matrix ((JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))) ((JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))) ℂ),
      inv * basis = 1 ∧
      inv * ((productJet (jetOrder m) (values (r,w))).map τ - err) * basis = block + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → block x y = 0) ∧
      Z.rank * R^31 ≤ a * Fintype.card ((JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k))))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) block‖ ≤ 2^(P*(smoothR m)^C₀)) →
    ThreeModelAt L F k d m D e₁ power c₀ E ((2:ℝ)^30*a + 2^30*(2*c:ℕ)) C₀ u T A 1 ⊥ g ((Q484.Tensor.tensorMatrix k Y₀).mulVec (algebraMap L ℂ ∘ base)) := by

  obtain ⟨c₀,hc₀,model⟩ := threeShiftScaledJointN6 base Y₀ hdet
  refine ⟨c₀,hc₀,?_⟩
  intro A power hA hp size deg scale hk ha η c heta
  filter_upwards [model A power hA hp scale hk ha η c heta] with i hm
  intro m D ℓ _ F _ _ _ _ _ e₁ imag himag degBound emb oriented roots σ
  obtain ⟨ζ,hζ,hroot⟩ := roots
  refine ⟨ζ,hζ,hroot,oriented,?_⟩
  intro E C₀ u T hC g prime _ place _ _ values bad hdeleted good
  exact hm e₁ E C₀ u T hC g σ (fun z => emb.commutes z) imag himag ζ hζ hroot
    prime place values bad hdeleted good degBound

#print axioms threeShiftOrientedJointN6
end Q484.MixedSlots
