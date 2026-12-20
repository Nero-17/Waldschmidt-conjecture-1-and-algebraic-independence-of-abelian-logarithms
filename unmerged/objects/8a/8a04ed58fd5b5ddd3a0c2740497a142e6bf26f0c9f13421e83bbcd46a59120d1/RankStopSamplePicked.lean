import Q484.HeightFull.RankStopSampleSequence
import Q484.HeightFull.RankStopWaveChoice
import Q484.HeightFull.ChosenSampledOrbit
import Q484.HeightFull.RankStopStageWave
import Q484.HeightFull.ChosenSampledWave
import Q484.HeightFull.ChosenWaveField
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {d : ℕ}
open Filter

open Q484.Height.MarkedProjection
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
open Q484.HeightGrid.Direct Q484.Signed.Direct Q484.ReceivingFull Q484.Signed Q484.Division IsDedekindDomain NumberField Q484.Upper Q484.HeightFull
set_option backward.isDefEq.respectTransparency true
open Q484.PositiveSection
theorem rankStopSamplePicked {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power u₀ : ℕ) (hb : 0 < b) 

    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r) (hd : 0 < d) (hp : 0 < exponent d (2*r))
    (c C eF : ℕ) (BF A₀ cM α₁ : ℝ) (ha : 0 < α₁)
    {c₀ : ℕ} (hc : 0 < c₀) (hA : 0 ≤ A₀)
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    :
    let cA := ((C+131:ℕ):ℝ)
    let budget := cA+2
    let Emin := cA+4
    (    ∀ (C₁ z E : ℝ) (v₀ : ℕ) (Cside : ℝ), Emin ≤ E → 154 ≤ v₀ →
      ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside → ((u₀+50:ℕ):ℝ) ≤ C₁ →
      max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ) → C₁ ≤ z → 6*z+1 ≤ E →
    (∀ᶠ t in atTop, (seq t : ℝ) * (Q484.Scales.degree b t (j t) : ℝ) ^ (2 * exponent d (2*r)) *
      smoothR (seq t) ^ ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ (seq t : ℝ) ^ 2) →
    (∀ᶠ i in atTop,
    let m := seq i
    let Δ := Q484.Scales.degree b i (j i)
    let archM := ((m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r)))*(smoothR m)^cA
    let W₀ := (m:ℝ)*(smoothR m)^((C+130:ℕ):ℝ)
        ∀ goal : Prop, (∀
    {F : Type} [Field F] [NumberField F] [Algebra Base F]
    [Algebra L F] [FiniteDimensional L F] [IsScalarTower ℚ L F] [IsGalois L F]
    [Fintype (F ≃ₐ[L] F)]
    [NeZero (m^(2*r))] [Nonempty (Fin ⌈X m^3⌉₊)]
    (ii : L) (hii : algebraMap L ℂ ii = Complex.I)
    (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
    (τ : F →ₐ[ℚ] ℂ) 
    (hτ : ∀ a : L, τ (algebraMap L F a) = algebraMap L ℂ a),
    let k := 2*r
    let N := m^k
    let β := Fin ⌈X m^3⌉₊
    let J₀ := jetOrder m
    let J₁ := ⌈(m:ℝ)*smoothR m^20⌉₊
    ∀ {G : Type}
    [Group G] [Fintype G] [DecidableEq G]
    (M₀ : Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)),
    let U₀ := fun _ : Fin k => M₀
    S.index = m → (∀ [Fintype S], sampledBounds (globalFullTransform U₀ h) m k N S) →
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let σ := P₁ ⊕ (Fin k → β)
    let full := collapsedFull P₁ (Fin k → β)
    let n := d^k*full.card
    let H := Fintype.card (JetIndex (fullᶜ).card J₁ × (((P₁ → ZMod N) ×
      ((Fin k × β) → JetIndex d J₀)) × (Fin (k*(⌈X m^3⌉₊*d)) → Fin N)))
    ∀ (χ : Fin k × β → G → G →* Fˣ) (phase : Fin k × β → G → Fin d → ZMod N)
    (coeff : ↥(allSelections (Fin k) (β × Fin d)) → σ → F) (ζ : F)
    (raw : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F),
    let labels := allowedLabels β (↑S : Set ((Fin k → Fin d) → ZMod N))
    let box := RetainedBox full m J₁
    let Y := Subtype labels × ((box × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    let right := jetRight χ phase full J₁ J₀ coeff ζ labels m
    ∀ (D₁ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hv : ∀ c j, τ (coeff c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (hq : ∀ a, Function.Bijective (phase a)) (hχ : ∀ a, Function.Injective (χ a))
    (hDM : ∀ a, D₁ a * U₀ a = 1)
    {B₁ : ℝ} (hB' : 1 ≤ B₁) (hM : ∀ a i j, ‖U₀ a i j‖ ≤ B₁)
    (hD : ∀ a i j, ‖D₁ a i j‖ ≤ B₁) (hB₁ : B₁ ≤ (m:ℝ)^A₀)
    {b₁ : ℝ} (hb₁ : 0 ≤ b₁)
    (hdv : ∀ i j, (c₀:F)*coeff i j ∈ (integralClosure ℤ F).toSubring)
    (hall : ∀ ψ : F →+* ℂ, ∀ i j, ‖ψ (coeff i j)‖ ≤ b₁)
    (hroot : ζ^N = 1),
    let rad := smoothR m
    ∀ {bad : ℕ} (hb₀ : b₁ ≤ (m:ℝ)^A₀) (hb : (bad:ℝ) ≤ 1*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hqmul : ∀ r a c, phase r (a*c) = phase r a + phase r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (hleft₀ : ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (raw u).map τ.toRingHom = frequencyIdeal τ.toRingHom χ phase hq (fun a => U₀ a.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*rad^(50:ℝ)))),
    let small := (m:ℝ)*rad^((C+129:ℕ):ℝ)
    ∀ {costL archL : ℝ} 
      (env : jointEnvelope (fun z => ∃ a i j, (raw a * corr) i j = z) costL)
      (hleft : ∀ (ψ : F →+* ℂ) a i j, ‖ψ ((raw a * corr) i j)‖ ≤ (2:ℝ)^archL)
      (hU : ((1-corr).rank:ℝ)*rad^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ))),
    costL ≤ small*Real.log 2 → archL ≤ small →
    let Z := singleLetters box (Subtype labels) (fun _ t => raw t * corr) right
    ∀
    (incl : ∀ v : ↥(primesOverFinset place (𝓞 F)), E₀ →+* receiveField F p place v)
    (letters : ↥(primesOverFinset place (𝓞 F)) → SingleAlphabet (Fin k × β) d m → Matrix Y Y (MvPolynomial (MarkParam I J) F))
    {deg : ℕ}
    {den : Ideal (𝓞 F)}
    (degBound : ∀ v t i j, (letters v t i j).totalDegree ≤ deg)

    (hletters : ∀ v t i j, gridIdealClear den (letters v t i j))

    (hden : den ≠ ⊥)
    (M : ℝ) (hM : 0 ≤ M) (hdM : (deg:ℝ) ≤ archM)
    (hArch : ∀ v (σ : F →ₐ[ℚ] ℂ) q x, ∑ y, nodeMass σ 1 (letters v q x y) ≤ (2:ℝ)^archM)

    (hbb₁ : 20*W₀ ≤ ((m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r)))*(smoothR m)^cA)
    (hM₀ : M ≤ (m:ℝ)*(smoothR m)^cM)

    (pair : ∀ v l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*(Q484.Scales.precision α₁ m Δ))) (algebraMap F (receiveField F p place v) (Z l i j))
      (eval (incl v ∘ x)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (letters v l i j))))

    [DecidablePred (pairedProlongation (F := F) L)]
    (fw : Q484.Local.complexBallApproximation F)
    (hdenCost : normalizedLogNorm den / Real.log 2 ≤ ((m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r)))*(smoothR m)^cA)
    {Γ : Type} (plane : PlanarInput Γ)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin ((auxU (2*r) m)^100*m^3+1)) × (F →ₐ[L] ℂ))]
    (models : ∀ (v : ↥(primesOverFinset place (𝓞 F))) (g : F ≃ₐ[L] F)
      {grid : ℕ}, 1 ≤ grid → grid ≤ m^5 → ∀ node : MarkParam I J → Fin grid,
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ) (direction : (Fin (2*r) → Fin d) → ℂ),
        Four (relabelGroup g₀ S) (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ:ℝ) E (some (budget+4+6)) power ((2:ℝ)^30*(2*d+2:ℕ)+1) Cside C₁ S g₀ direction
          (orbitEmbedding τ g).toRingHom Y
          (fun q => (letters v q).map (eval (fun a => gridNode F (node a)))) H n (m^(2*r)) (gridS (2*r) m)),
    goal) → goal)) →
    ChosenOrbitSequenceAt row col r f a p x seq := by
  intro cA budget Emin supply
  obtain ⟨C₁,z,E,v₀,Cside,hE,hv,hs,hc₁,ht,hz,he,hm,run⟩ :=
    rankStopWavePrices row col r f a hb j seq power scale hr hd hp budget Emin u₀
  exact rankStopSampleSequence row col r f a b j seq d power C₁ E Cside scale hr hd hp
    c C eF BF A₀ cM α₁ ha hc hA p place L x hE run
    (supply C₁ z E v₀ Cside hE hv hs hc₁ ht hz he hm)
#print axioms rankStopSamplePicked
end Q484.CompareFull.Split
