import Q484.SignedFull.ChosenSampledOrbitRows22
import Q484.HeightFull.ChosenMovingCoeff
import Q484.HeightFull.ChosenStageJoint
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
theorem chosenRightOrbitRows22 {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power : ℕ) (budget C₁ E Cside : ℝ) 
    (run : rankStopWaveRun row col r f a b j seq d power budget C₁ E Cside)
    (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i)))
    (hr : 0 < r) (hd : 0 < d) (c C eF : ℕ) (BF A₀ cA cM α₁ : ℝ) (ha : 0 < α₁)
    (hA : 0 ≤ A₀) :
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := Q484.Scales.degree b i (j i)
    let archM := ((m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r)))*(smoothR m)^cA
    let W₀ := (m:ℝ)*(smoothR m)^((C+130:ℕ):ℝ)
    ∀
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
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
    ∀ (ix : Fin d → Col I J) (M₀ : Matrix (Fin d) (Fin d) ℂ)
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
    let coeff := movingDirection β (fun v : Fin k → Fin d => pureCoordinates k (direction I J F) (ix ∘ v))
    ∀ (ζ : F) (χ₀ : G → G →* Fˣ)
    (hχ₀ : Function.Injective χ₀) (hval : ∀ x y, (χ₀ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (raw : (Fin k × β) × BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F),
    let χ := fun _ : Fin k × β => χ₀
    let labels := allowedLabels β (↑S : Set ((Fin k → Fin d) → ZMod N))
    let box := RetainedBox full m J₁
    let Y := Subtype labels × ((box × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    let right := jetRight χ phase full J₁ J₀ coeff ζ labels m
    ∀ (D₁ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (hDM : ∀ a, D₁ a * U₀ a = 1)
    {B₁ : ℝ} (hB' : 1 ≤ B₁) (hM : ∀ a i j, ‖U₀ a i j‖ ≤ B₁)
    (hD : ∀ a i j, ‖D₁ a i j‖ ≤ B₁) (hB₁ : B₁ ≤ (m:ℝ)^A₀)
    (hroot : ζ^N = 1),
    let rad := smoothR m
    ∀ {bad : ℕ} (hb : (bad:ℝ) ≤ 1*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft₀ : ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (raw (r,u)).map τ.toRingHom = frequencyIdeal τ.toRingHom χ phase hq (fun a => U₀ a.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*rad^(50:ℝ)))),
    let small := (m:ℝ)*rad^((C+129:ℕ):ℝ)
    ∀ {costL archL : ℝ} 
      (env : jointEnvelope (fun z => ∃ a i j, (raw a * corr) i j = z) costL)
      (hleft : ∀ (ψ : F →+* ℂ) a i j, ‖ψ ((raw a * corr) i j)‖ ≤ (2:ℝ)^archL)
      (hU : ((1-corr).rank:ℝ)*rad^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ))),
    costL ≤ small*Real.log 2 → archL ≤ small →
    let Z := singleLetters box (Subtype labels) (fun r t => raw (r,t) * corr) right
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
    ChosenOrbitDataAt row col r f a (2*r) d (eF+1) 3 1 ((C+131:ℕ):ℝ) cM cA E budget α₁ p place L x m Δ (2*(gridZ m)⁻¹) := by
  filter_upwards [chosenSampledOrbitRows22 row col r f a b j seq d power budget C₁ E Cside run scale hr hd c C eF BF A₀ cA cM α₁ ha (c₀:=1) (by decide) hA,scale.m_top.eventually (eventually_ge_atTop 1)] with i recv hm
  intro m Δ archM W₀ Base _ _ p _ place _ _ _ L _ _ _ E₀ _ _ x F _ _ _ _ _ _ _ _ nz nb ii hii hfield τ hτ
  intro k N β J₀ J₁ G ix M₀ S h U₀ hs hsample P₁ full n H phase hq coeff ζ χ₀ hχ₀ hval raw corr χ labels box Y right
  intro D₁ hζ hDM B₁ hB' hM' hD hB₁ hroot rad bad hb hleft₀
  obtain ⟨hv,hdv,hall,hb₀⟩ := chosenMovingCoeff (k:=k) β ix τ hm hA
  have hmul : ∀ r a c, χ r (a*c) = χ r a * χ r c := by
    intro r a c
    have sym (u v : G) : χ₀ u v = χ₀ v u := by
      apply Units.ext
      rw [hval,hval,dotProduct_comm]
    apply MonoidHom.ext
    intro y
    change χ₀ (a*c) y = χ₀ a y * χ₀ c y
    rw [sym (a*c) y,map_mul,sym y a,sym y c]
  intro small costL archL env hleft hU hcost harch
  exact recv p place L x ii hii hfield τ hτ M₀ h S hs hsample χ phase coeff ζ raw corr D₁ hv hζ hq
    (fun _ => hχ₀) hDM hB' hM' hD hB₁ zero_le_one hdv hall hroot hb₀ hb (fun _ _ _ => rfl) hmul hleft₀ env hleft hU hcost harch
#print axioms chosenRightOrbitRows22
end Q484.CompareFull.Split

