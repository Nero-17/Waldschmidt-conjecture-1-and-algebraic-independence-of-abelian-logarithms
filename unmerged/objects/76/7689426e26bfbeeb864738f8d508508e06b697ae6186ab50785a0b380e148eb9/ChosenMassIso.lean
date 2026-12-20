import Q484.HeightFull.ChosenSampledOrbit
import Q484.HeightFull.ChosenMovingCoeff
import Q484.HeightFull.ChosenStageJoint
import Q484.HeightFull.ChosenStageLetterBudget
import Q484.HeightFull.ChosenLetterMass

namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {d : ℕ}
open Filter

open Q484.Height.MarkedProjection
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
local notation "J" => (PairIndex I)
open Q484.Signed.Direct Q484.HeightDisk
open NumberField IsDedekindDomain Q484.HeightGrid Q484.Division Q484.MovingCompare
open scoped NumberField
open Q484.HeightGrid.Direct Q484.ReceivingFull Q484.PositiveSection
theorem chosenJointMassPaid [Nonempty (MarkParam I J)]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power : ℕ) (budget C₁ E Cside : ℝ) 
    (run : rankStopWaveRun row col r f a b j seq d power budget C₁ E Cside)
    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r) (hd : 0 < d) (c C eF : ℕ) (BF A₀ cA cM α₁ : ℝ) (ha : 0 < α₁)
    (hA : 0 ≤ A₀) (ix : Fin d ≃ Col I J) (p : ℕ) [Fact p.Prime]
    (hc₀ : 0 < gridDenominator row col r f a) {A : ℝ} (ha' : 43 ≤ A) (hA' : A+1 ≤ cA) (up : ∀ᶠ i in atTop,
    let m := seq i
    let Δ := Q484.Scales.degree b i (j i)
    let archM := ((m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r)))*(smoothR m)^cA
    let W₀ := (m:ℝ)*(smoothR m)^((C+130:ℕ):ℝ)
    ∀
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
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
    let G := Multiplicative (Fin d → ZMod N)
    ∀ (M₀ : Matrix (Fin d) (Fin d) ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)),
    let h := fun v : Fin k → Fin d => τ (pureCoordinates k (direction I J F) (ix ∘ v))
    let U₀ := fun _ : Fin k => M₀
    S.index = m → (∀ [Fintype S], sampledBounds (globalFullTransform U₀ h) m k N S) →
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let n := d^k*full.card
    let H := Fintype.card (JetIndex (fullᶜ).card J₁ × (((P₁ → ZMod N) ×
      ((Fin k × β) → JetIndex d J₀)) × (Fin (k*(⌈X m^3⌉₊*d)) → Fin N)))
    let phase := (divisionQ : Fin k × β → G → Fin d → ZMod N)
    let hq : ∀ a, Function.Bijective (phase a) := divisionQ_bijective
    ∀ (ζ : F) (χ₀ : G → G →* Fˣ)
    (hχ₀ : Function.Injective χ₀) (hval : ∀ x y, (χ₀ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (raw : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F),
    let χ := fun _ : Fin k × β => χ₀
    let labels := allowedLabels β (↑S : Set ((Fin k → Fin d) → ZMod N))
    let box := RetainedBox full m J₁
    let Y := Subtype labels × ((box × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    ∀ (D₁ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (hDM : ∀ a, D₁ a * U₀ a = 1)
    {B₁ : ℝ} (hB' : 1 ≤ B₁) (hM : ∀ a i j, ‖U₀ a i j‖ ≤ B₁)
    (hD : ∀ a i j, ‖D₁ a i j‖ ≤ B₁) (hB₁ : B₁ ≤ (m:ℝ)^A₀)
    (hroot : ζ^N = 1),
    let rad := smoothR m
    ∀ {bad : ℕ} (hb : (bad:ℝ) ≤ 1*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft₀ : ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (raw u).map τ.toRingHom = frequencyIdeal τ.toRingHom χ phase hq (fun a => U₀ a.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*rad^(50:ℝ)))),
    let small := (m:ℝ)*rad^((C+129:ℕ):ℝ)
    ∀ {costL archL : ℝ},
    costL ≤ small*Real.log 2 → archL ≤ small →
    ∀
    (incl : ∀ v : ↥(primesOverFinset place (𝓞 F)), E₀ →+* receiveField F p place v)
    (hf : aeval (projectMarks x) f = 0) (D₀ : ℕ)
    (shift : ↥(primesOverFinset place (𝓞 F)) → Equiv.Perm G)
    (except : ↥(primesOverFinset place (𝓞 F)) → BoundedFrequency d m → Finset G)
    (poly : BoundedFrequency d m → G → (Fin d → ℕ) → MvPolynomial (MarkParam I J) F)
    (s₀ : ℕ)
    {M polyCost polyArch : ℝ} (hM : 0 ≤ M) 
    (hbb₁ : 20*W₀ ≤ ((m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r)))*(smoothR m)^cA)
    (hM₀ : M ≤ (m:ℝ)*(smoothR m)^cM)
    [DecidablePred (pairedProlongation (F := F) L)]
    (fw : Q484.Local.complexBallApproximation F)
    {Γ : Type} (plane : PlanarInput Γ)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin ((auxU (2*r) m)^100*m^3+1)) × (F →ₐ[L] ℂ))],
    let P₀ := (m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r))
    let lim := P₀*rad^(A-1)
    let precision₀ := Q484.Scales.precision α₁ m Δ
    let Y₀ := JetIndex d J₀ × G
    let σ₀ := fun v : ↥(primesOverFinset place (𝓞 F)) => algebraMap F (receiveField F p place v)
    (m:ℝ)*rad^25 ≤ M → M ≤ lim → precision₀ ≤ lim → costL + 2*polyCost ≤ lim →
    let ee := ⌈M / (Real.log p / Real.log 2)⌉₊
    let level := 2 * ee + ⌈40 * precision₀ / (Real.log p / Real.log 2)⌉₊ + 1
    let archT := (2:ℝ)^polyArch
    let costT := 2*polyCost
    let archLift := (Fintype.card Y₀ : ℝ) * (Real.exp (ballThreshold F) * (p:ℝ)^level / (p:ℝ)^ee)^2
    let costLift := 2 * (ee:ℝ) * Real.log p + Real.log (max 1 archLift)
    let B := (Fintype.card Y₀:ℝ) * (((D₀:ℝ)+1)^Fintype.card (MarkParam I J) * (archT + archLift))
    let deg := max D₀ ((J₁ + full.card*(m-1))*fixedDegree row col r f a)
    let C₀ := globalMass Finset.univ (fun w : Word I J r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f a ℚ w))
    let bb := max 1 (C₀ * ((deg+1:ℕ):ℝ)^fixedDegree row col r f a)
    let rightB := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          bb * (1 + J₀ : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m-1))
    (deg:ℝ) ≤ archM →
    Fintype.card Y * (gridMassFactor (MarkParam I J) deg * max (B * ((deg+1:ℕ):ℝ)^D₀) rightB) ≤ (2:ℝ)^archM →
    (∃ T : Matrix Y₀ Y₀ F, ((1-T).rank:ℝ)*rad^31 ≤ (Fintype.card Y₀:ℝ)*(2*(s₀:ℝ)) ∧
    ∃ corr : Matrix Y₀ Y₀ F, ∃ lift : ↥(primesOverFinset place (𝓞 F)) → BoundedFrequency d m → Matrix Y₀ Y₀ F,
    let repl := fun v u => eraseRows ((Finset.univ (α := JetIndex d J₀)) ×ˢ except v u)
      (waveShear (productPerm d J₀ (shift v)) (productJet J₀ (poly u))) *
      (waveShear (productPerm d J₀ (shift v)) T).map (MvPolynomial.C : F →+* MvPolynomial (MarkParam I J) F) +
      (lift v u).map MvPolynomial.C
    let letters := fun w => modelReplacement labels full m J₁ J₀ (fun _ => repl w)
      (fun v => coefficients row col r f a F (ix ∘ v)) χ ζ phase
    ((1-corr).rank:ℝ)*rad^31 ≤ (Fintype.card Y₀:ℝ)*(2*(c:ℝ)) ∧
    (∀ (v : ↥(primesOverFinset place (𝓞 F))) (g : F ≃ₐ[L] F)
      {grid : ℕ}, 1 ≤ grid → grid ≤ m^5 → ∀ node : MarkParam I J → Fin grid,
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ) (direction : (Fin (2*r) → Fin d) → ℂ),
        Four (relabelGroup g₀ S) (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ:ℝ) E (some (budget+4+6)) power ((2:ℝ)^30*(2*d+2:ℕ)+1) Cside C₁ S g₀ direction
          (orbitEmbedding τ g).toRingHom Y
          (fun q => (letters v q).map (eval (fun a => gridNode F (node a)))) H n (m^(2*r)) (gridS (2*r) m)) ∧
    (∀ (ψ : F →+* ℂ) u i j, ‖ψ ((raw u * corr) i j)‖ ≤ (2:ℝ)^archL) ∧
    jointEnvelope (fun z => ∃ u i j, (raw u * corr) i j = z) costL ∧
    ∃ E : Ideal (𝓞 F), ∀ {r N : ℕ} [NeZero N] {β : Type} [Fintype β] [DecidableEq β]
    (labels : (↥(allSelections (Fin (2*r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype labels)] [DecidableEq (Subtype labels)]
    (full : Finset (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β))) (J₁ : ℕ)
    (χ : (Fin (2*r) × β) → G → G →* Fˣ) (ζ : F) (phase : (Fin (2*r) × β) → G → Fin d → ZMod N)
    (ix : Fin d ≃ Col I J) (f : MvPolynomial (MarkIndex I J) ℚ) (anchor : MarkIndex I J → ℤ)
    (Z : SingleAlphabet (Fin (2*r) × β) d m → Matrix (Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))) (Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))) F)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m J₁) (Subtype labels) (fun _ u => raw u * corr)
      (jetRight χ phase full J₁ J₀ (movingDirection β
        (fun v => pureCoordinates (2*r) (direction I J F) (ix ∘ v))) ζ labels m) l)
    (hf : aeval (projectMarks x) f = 0)
    (hM : ((Fintype.card (Fin (2*r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ (2:ℝ)^M)
    {small : ℝ}
    (hroot : ζ ^ N = 1)
    (hden : Real.log ((Fintype.card (Fin (2*r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ small * Real.log 2) 
    (hχ : ∀ s, Function.Injective (χ s)),
    let cost := costL + (costT + costLift + Real.log 2)
    let B := (Fintype.card Y₀:ℝ) * (((D₀:ℝ)+1)^Fintype.card (MarkParam I J) * (archT + archLift))
    let T := J₁ + full.card * (m-1)
    let n := Fintype.card (Fin (2*r) × β → G) * (gridDenominator row col r f anchor)^T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 F)}
    let letters := fun w => modelReplacement labels full m J₁ J₀ (fun _ => repl w)
      (fun v => coefficients row col r f anchor F (ix ∘ v)) χ ζ phase
    let deg := max D₀ ((J₁ + full.card*(m-1))*fixedDegree row col r f anchor)
    let C₀ := globalMass Finset.univ (fun w : Word I J r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f anchor ℚ w))
    let bb := max 1 (C₀ * ((deg+1:ℕ):ℝ)^fixedDegree row col r f anchor)
    let rightB := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          bb * (1 + J₀ : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m-1))
    let Y := Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))
    den ≠ ⊥ ∧
    normalizedLogNorm den ≤ cost + (small * Real.log 2 + T * Real.log (gridDenominator row col r f anchor : ℝ)) ∧
    (∀ w l i j, (letters w l i j).totalDegree ≤ deg) ∧
    (∀ w l i j, gridIdealClear den (letters w l i j)) ∧
    (∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (letters w l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam I J) deg * max (B * ((deg+1:ℕ):ℝ)^D₀) rightB)) ∧
    ∀ w l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*precision₀)) (σ₀ w (Z l i j))
      (eval (incl w ∘ x) (MvPolynomial.map (σ₀ w) (letters w l i j)))) →
    ChosenOrbitDataAt row col r f a (2*r) d (eF+1) 3 1 ((C+131:ℕ):ℝ) cM cA E budget α₁ p place L x m Δ (2*(gridZ m)⁻¹)) :
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := Q484.Scales.degree b i (j i)
    let archM := ((m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r)))*(smoothR m)^cA
    let W₀ := (m:ℝ)*(smoothR m)^((C+130:ℕ):ℝ)
    ∀
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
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
    let G := Multiplicative (Fin d → ZMod N)
    ∀ (M₀ : Matrix (Fin d) (Fin d) ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)),
    let h := fun v : Fin k → Fin d => τ (pureCoordinates k (direction I J F) (ix ∘ v))
    let U₀ := fun _ : Fin k => M₀
    S.index = m → (∀ [Fintype S], sampledBounds (globalFullTransform U₀ h) m k N S) →
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let n := d^k*full.card
    let H := Fintype.card (JetIndex (fullᶜ).card J₁ × (((P₁ → ZMod N) ×
      ((Fin k × β) → JetIndex d J₀)) × (Fin (k*(⌈X m^3⌉₊*d)) → Fin N)))
    let phase := (divisionQ : Fin k × β → G → Fin d → ZMod N)
    let hq : ∀ a, Function.Bijective (phase a) := divisionQ_bijective
    ∀ (ζ : F) (χ₀ : G → G →* Fˣ)
    (hχ₀ : Function.Injective χ₀) (hval : ∀ x y, (χ₀ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (raw : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F),
    let χ := fun _ : Fin k × β => χ₀
    let labels := allowedLabels β (↑S : Set ((Fin k → Fin d) → ZMod N))
    let box := RetainedBox full m J₁
    let Y := Subtype labels × ((box × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    ∀ (D₁ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (hDM : ∀ a, D₁ a * U₀ a = 1)
    {B₁ : ℝ} (hB' : 1 ≤ B₁) (hM : ∀ a i j, ‖U₀ a i j‖ ≤ B₁)
    (hD : ∀ a i j, ‖D₁ a i j‖ ≤ B₁) (hB₁ : B₁ ≤ (m:ℝ)^A₀)
    (hroot : ζ^N = 1),
    let rad := smoothR m
    ∀ {bad : ℕ} (hb : (bad:ℝ) ≤ 1*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft₀ : ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (raw u).map τ.toRingHom = frequencyIdeal τ.toRingHom χ phase hq (fun a => U₀ a.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*rad^(50:ℝ)))),
    let small := (m:ℝ)*rad^((C+129:ℕ):ℝ)
    ∀ {costL archL : ℝ},
    costL ≤ small*Real.log 2 → archL ≤ small →
    ∀
    (incl : ∀ v : ↥(primesOverFinset place (𝓞 F)), E₀ →+* receiveField F p place v)
    (hf : aeval (projectMarks x) f = 0) (D₀ : ℕ)
    (shift : ↥(primesOverFinset place (𝓞 F)) → Equiv.Perm G)
    (except : ↥(primesOverFinset place (𝓞 F)) → BoundedFrequency d m → Finset G)
    (poly : BoundedFrequency d m → G → (Fin d → ℕ) → MvPolynomial (MarkParam I J) F)
    (s₀ : ℕ)
    {M polyCost polyArch : ℝ} (hM : 0 ≤ M) 
    (hbb₁ : 20*W₀ ≤ ((m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r)))*(smoothR m)^cA)
    (hM₀ : M ≤ (m:ℝ)*(smoothR m)^cM)
    [DecidablePred (pairedProlongation (F := F) L)]
    (fw : Q484.Local.complexBallApproximation F)
    {Γ : Type} (plane : PlanarInput Γ)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin ((auxU (2*r) m)^100*m^3+1)) × (F →ₐ[L] ℂ))],
    let P₀ := (m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r))
    let lim := P₀*rad^(A-1)
    let precision₀ := Q484.Scales.precision α₁ m Δ
    let Y₀ := JetIndex d J₀ × G
    let σ₀ := fun v : ↥(primesOverFinset place (𝓞 F)) => algebraMap F (receiveField F p place v)
    (m:ℝ)*rad^25 ≤ M → M ≤ lim → precision₀ ≤ lim → costL + 2*polyCost ≤ lim →
    let ee := ⌈M / (Real.log p / Real.log 2)⌉₊
    let level := 2 * ee + ⌈40 * precision₀ / (Real.log p / Real.log 2)⌉₊ + 1
    let archT := (2:ℝ)^polyArch
    let costT := 2*polyCost
    let archLift := (Fintype.card Y₀ : ℝ) * (Real.exp (ballThreshold F) * (p:ℝ)^level / (p:ℝ)^ee)^2
    let costLift := 2 * (ee:ℝ) * Real.log p + Real.log (max 1 archLift)
    let B := (Fintype.card Y₀:ℝ) * (((D₀:ℝ)+1)^Fintype.card (MarkParam I J) * (archT + archLift))
    let deg := max D₀ ((J₁ + full.card*(m-1))*fixedDegree row col r f a)
    let C₀ := globalMass Finset.univ (fun w : Word I J r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f a ℚ w))
    let bb := max 1 (C₀ * ((deg+1:ℕ):ℝ)^fixedDegree row col r f a)
    let rightB := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          bb * (1 + J₀ : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m-1))
    let s := Fintype.card ↥(allSelections (Fin k) (β × Fin d))
    let t := Fintype.card (P₁ ⊕ (Fin k → β))
    let T := J₁ + full.card * (m-1)
    ∀ {C₂ u : ℝ}, 0 ≤ u → A+2 ≤ C₂ → C₂+u+u+2 ≤ cA →
    polyArch ≤ lim →
    (Fintype.card Y₀ : ℝ) ≤ (2:ℝ)^(P₀*rad^A) →
    ((D₀:ℝ)+1)^Fintype.card (MarkParam I J) ≤ (2:ℝ)^(P₀*rad^A) →
    Real.logb 2 (max 1 (Fintype.card Y:ℝ)) ≤ P₀*rad^C₂ →
    (deg:ℝ)+2 ≤ P₀*rad^C₂ →
    (T:ℝ) ≤ P₀*rad^C₂ →
    1 + Real.logb 2 (max 1 (s:ℝ)) + Real.logb 2 (max 1 (t:ℝ)) +
      (Real.logb 2 (max 1 C₀) + Real.logb 2 ((deg:ℝ)+1)*fixedDegree row col r f a) +
      Real.logb 2 (1+(J₀:ℝ))*Fintype.card (Fin k × β) ≤ rad^u →
    Real.logb 2 ((deg:ℝ)+1) ≤ rad^u →
    (Fintype.card (MarkParam I J):ℝ) ≤ rad^u →
    (∃ T : Matrix Y₀ Y₀ F, ((1-T).rank:ℝ)*rad^31 ≤ (Fintype.card Y₀:ℝ)*(2*(s₀:ℝ)) ∧
    ∃ corr : Matrix Y₀ Y₀ F, ∃ lift : ↥(primesOverFinset place (𝓞 F)) → BoundedFrequency d m → Matrix Y₀ Y₀ F,
    let repl := fun v u => eraseRows ((Finset.univ (α := JetIndex d J₀)) ×ˢ except v u)
      (waveShear (productPerm d J₀ (shift v)) (productJet J₀ (poly u))) *
      (waveShear (productPerm d J₀ (shift v)) T).map (MvPolynomial.C : F →+* MvPolynomial (MarkParam I J) F) +
      (lift v u).map MvPolynomial.C
    let letters := fun w => modelReplacement labels full m J₁ J₀ (fun _ => repl w)
      (fun v => coefficients row col r f a F (ix ∘ v)) χ ζ phase
    ((1-corr).rank:ℝ)*rad^31 ≤ (Fintype.card Y₀:ℝ)*(2*(c:ℝ)) ∧
    (∀ (v : ↥(primesOverFinset place (𝓞 F))) (g : F ≃ₐ[L] F)
      {grid : ℕ}, 1 ≤ grid → grid ≤ m^5 → ∀ node : MarkParam I J → Fin grid,
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ) (direction : (Fin (2*r) → Fin d) → ℂ),
        Four (relabelGroup g₀ S) (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ:ℝ) E (some (budget+4+6)) power ((2:ℝ)^30*(2*d+2:ℕ)+1) Cside C₁ S g₀ direction
          (orbitEmbedding τ g).toRingHom Y
          (fun q => (letters v q).map (eval (fun a => gridNode F (node a)))) H n (m^(2*r)) (gridS (2*r) m)) ∧
    (∀ (ψ : F →+* ℂ) u i j, ‖ψ ((raw u * corr) i j)‖ ≤ (2:ℝ)^archL) ∧
    jointEnvelope (fun z => ∃ u i j, (raw u * corr) i j = z) costL ∧
    ∃ E : Ideal (𝓞 F), ∀ {r N : ℕ} [NeZero N] {β : Type} [Fintype β] [DecidableEq β]
    (labels : (↥(allSelections (Fin (2*r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype labels)] [DecidableEq (Subtype labels)]
    (full : Finset (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β))) (J₁ : ℕ)
    (χ : (Fin (2*r) × β) → G → G →* Fˣ) (ζ : F) (phase : (Fin (2*r) × β) → G → Fin d → ZMod N)
    (ix : Fin d ≃ Col I J) (f : MvPolynomial (MarkIndex I J) ℚ) (anchor : MarkIndex I J → ℤ)
    (Z : SingleAlphabet (Fin (2*r) × β) d m → Matrix (Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))) (Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))) F)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m J₁) (Subtype labels) (fun _ u => raw u * corr)
      (jetRight χ phase full J₁ J₀ (movingDirection β
        (fun v => pureCoordinates (2*r) (direction I J F) (ix ∘ v))) ζ labels m) l)
    (hf : aeval (projectMarks x) f = 0)
    (hM : ((Fintype.card (Fin (2*r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ (2:ℝ)^M)
    {small : ℝ}
    (hroot : ζ ^ N = 1)
    (hden : Real.log ((Fintype.card (Fin (2*r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ small * Real.log 2) 
    (hχ : ∀ s, Function.Injective (χ s)),
    let cost := costL + (costT + costLift + Real.log 2)
    let B := (Fintype.card Y₀:ℝ) * (((D₀:ℝ)+1)^Fintype.card (MarkParam I J) * (archT + archLift))
    let T := J₁ + full.card * (m-1)
    let n := Fintype.card (Fin (2*r) × β → G) * (gridDenominator row col r f anchor)^T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 F)}
    let letters := fun w => modelReplacement labels full m J₁ J₀ (fun _ => repl w)
      (fun v => coefficients row col r f anchor F (ix ∘ v)) χ ζ phase
    let deg := max D₀ ((J₁ + full.card*(m-1))*fixedDegree row col r f anchor)
    let C₀ := globalMass Finset.univ (fun w : Word I J r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f anchor ℚ w))
    let bb := max 1 (C₀ * ((deg+1:ℕ):ℝ)^fixedDegree row col r f anchor)
    let rightB := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          bb * (1 + J₀ : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m-1))
    let Y := Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → G)) × (Fin (2*r) × β → JetIndex d J₀))
    den ≠ ⊥ ∧
    normalizedLogNorm den ≤ cost + (small * Real.log 2 + T * Real.log (gridDenominator row col r f anchor : ℝ)) ∧
    (∀ w l i j, (letters w l i j).totalDegree ≤ deg) ∧
    (∀ w l i j, gridIdealClear den (letters w l i j)) ∧
    (∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (letters w l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam I J) deg * max (B * ((deg+1:ℕ):ℝ)^D₀) rightB)) ∧
    ∀ w l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*precision₀)) (σ₀ w (Z l i j))
      (eval (incl w ∘ x) (MvPolynomial.map (σ₀ w) (letters w l i j)))) →
    ChosenOrbitDataAt row col r f a (2*r) d (eF+1) 3 1 ((C+131:ℕ):ℝ) cM cA E budget α₁ p place L x m Δ (2*(gridZ m)⁻¹) := by
  filter_upwards [up,
    chosenLiftPrice scale (show 2 ≤ 2*r by omega) hd hc₀ eF p (Fact.out : p.Prime).one_lt BF ha' hA',
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)] with i recv price hr₂
  intro m Δ archM W₀ Base _ _ place _ _ _ L _ _ _ E₀ _ _ x F _ _ _ _ _ _ _ _ nz nb ii hii hfield τ hτ
  intro k N β J₀ J₁ G M₀ S h U₀ hs hsample P₁ full n H phase hq ζ χ₀ hχ₀ hval raw χ labels box Y
  intro D₁ hζ hDM B₁ hB' hM' hD hB₁ hroot rad bad hb hleft₀
  intro small costL archL hcost harch incl hf D₀ shift except poly s₀ M polyCost polyArch hM hbb₁ hM₀ _ fw Γ plane _
  intro P₀ lim precision₀ Y₀ σ₀ hM25 hML hP hc ee level archT costT archLift costLift B deg C₀ bb rightB s t T C₂ u hu hAC hCA hpoly hy hd₀ hY hdeg hT hRight hlog hV stage
  have hrad : 2 ≤ rad := hr₂
  have hp₀ : 0 ≤ P₀ := by unfold P₀; positivity
  have hl : 0 ≤ archLift := by unfold archLift; positivity
  have ht : 0 ≤ archT := by unfold archT; positivity
  have hp := (price phase hq F hfield hM25 hML hP hc hpoly).2.2.1
  obtain ⟨hdM,hsize⟩ := chosenLetterMass (MarkParam I J) (Fintype.card Y) (Fintype.card Y₀)
    D₀ T (fixedDegree row col r f a) s t J₀ (Fintype.card (Fin k × β)) archT archLift C₀
    rad A C₂ u cA P₀ hp₀ hrad hu hCA ht hl hp hy hd₀ hAC hY hdeg hT hRight hlog hV
  exact recv (polyArch:=polyArch) (polyCost:=polyCost) place L x ii hii hfield τ hτ M₀ S hs hsample ζ χ₀ hχ₀ hval raw
    D₁ hζ hDM hB' hM' hD hB₁ hroot hb hleft₀ hcost harch incl hf D₀ shift except poly s₀ hM hbb₁ hM₀ fw plane
    hM25 hML hP hc hdM hsize stage
#print axioms chosenJointMassPaid
end Q484.CompareFull.Split



