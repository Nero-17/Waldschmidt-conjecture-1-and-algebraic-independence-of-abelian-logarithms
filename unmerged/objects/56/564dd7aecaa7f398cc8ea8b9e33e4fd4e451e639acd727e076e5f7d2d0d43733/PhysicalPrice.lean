import Q484.SignedFull.CommonPhysicalCorrected
import Q484.SignedFull.PriceUniform
import Q484.SignedFull.RegisterEntryBounds
namespace Q484.HeightGrid
open Q484.Signed Q484.Upper Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)



open Q484.Corners Q484.General Q484.TraceFull Q484.ExtensionsFull Q484.MovingCompare Q484.TraceNext Q484.CompareFull Q484.Quant Q484.Scales Filter Asymptotics
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
theorem cm_receive_physical {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdegree : Tendsto deg atTop atTop)
    (hscale : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k d₀ : ℕ} (hk : 2 ≤ k) (hd : 0 < d₀) (hpositive : 0 < exponent d₀ k)
    (initial : ℕ → ℝ)
    (hinitial : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (seq i):ℝ)^(-c))) :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m

    ∀ (h m₀ N₂ s₀ : ℕ) {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {E : Type} [Field E] [CharZero E] (x : MarkParam I J → E)
    (emb : ∀ v, E →ₐ[ℚ] receiveField F p place v)
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MvPolynomial (MarkParam I J) F)
    {V : Type} [Fintype V] (n₀ : ℕ) (idx : V → Option (MarkIndex I J))
    (shift : Ideal (𝓞 F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → MvPolynomial V F)
    (D : Ideal (𝓞 F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → MvPolynomial (MarkParam I J) F)
    (eqD : ∀ v i j, D v i j = chartSubstitution row col n₀ idx (shift v i j))
    (T : Ideal (𝓞 F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MvPolynomial (MarkParam I J) F)
    (corr : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j, P v i j = chartWords r id (D v i j) (T v i j))
    {Term : Type} (series : Ideal (𝓞 F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MarkSeries I J F Term)
    (c₀ : I → F) (cut jetDegree : ℕ)
    (hdeg : cut + jetDegree + fixedDegree row col r f a ≤ d)
    (degD : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j, (shift v i j).totalDegree * 2 ≤ cut + jetDegree)
    (hp₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      T v i j w = jetCut ((series v i j w).layer c₀) cut)
    (degree : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w h, h ≤ cut →
      ∀ b ∈ (series v i j w).terms h, ((series v i j w).jet h b).totalDegree ≤ jetDegree)
    (A : Matrix (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) (sliceEndpoint h m₀ N₂ s₀) F) (B bits : ↥(primesOverFinset place (𝓞 F)) → ℝ)
    (height : ℝ) (hh : 0 ≤ height)
    (hB : ∀ v, 1 ≤ B v)
    (hbits : ∀ v, 0 ≤ bits v)
    (entryBound : ∀ v, B v ≤ (2 : ℝ)^(bits v))
    (pair : ∀ v i j, localPair (B v) ((2 : ℝ)^(-(height + (t : ℝ)*bits v)))
      (algebraMap F (receiveField F p place v) (A i j))
      (eval (((emb v) ∘ x) ∘ id)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (D v.val i j))))
    (q : ℕ)
    (e : Ideal (𝓞 F) → ℕ)
    (den : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hden : ∀ v, den v ∈ v.val ^ e v.val)
    (hheight : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height)
    (mult : F) (hmult : mult ≠ 0)
    (hc : discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) e) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (imag : L) (hi : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (gain rad br cr dr charge : ℝ) (hg : 0 < gain) (hr : 2 ≤ rad)
    (hbase : rad ^ (-cr) * (Module.finrank ℚ L : ℝ) < 2) (hcost : charge ≤ gain * rad ^ (br - 1))
    (fw : Q484.Local.complexBallApproximation F)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z f)
    (polar modulus : ℂ) (hmodulus : modulus ≠ 0) (v₁ : I → ℂ × ℂ) (z₁ : J → ℂ)
    (hu₁ : U.det ≠ 0) (D₁ l₁ k₁ j₁ : ℕ) (H₁ : ℕ → ℤ) (ε₁ : ℕ → ℝ)
    (hl₁ : stageCutoff r row col polar modulus U v₁ z₁ hmodulus hu₁ f a Φ ha read D₁ ≤ l₁)
    (hk₁ : l₁ ≤ k₁) (hk₂ : k₁ ≤ 2*l₁) (hL₁ : t*d+1 ≤ k₁^D₁)
    (prev : ∀ i < j₁, H₁ i ≤ ((2^(l₁^4) : ℕ) : ℤ) ∧ ε₁ i ≤ ((2:ℝ)^(2*l₁^5))⁻¹)
    (hW₁ : W = markedStage r (markNormalized row col polar modulus U v₁ z₁ 0 0) H₁ ε₁ j₁)
    (stable : ∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix row col polar modulus u c) x ∈ W)
    (hrad₁ : ((2:ℝ)^(k₁^4))⁻¹ ≤ radius)
    (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (ht : 0 < t) (base₀ N₀ factor₀ degree₀ : ℕ) (hbase₀ : 0 < base₀) (hN₀ : 0 < N₀)
    (envCost : ℝ)
    (env : Q484.Local.jointEnvelope (fun z => ∃ v ∈ primesOverFinset place (𝓞 F),
      ∃ i j d, (shift v i j).coeff d = z) envCost)
    (integral₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      (series v i j w).integralTerms c₀ base₀ N₀ factor₀ cut degree₀ jetDegree)

    (cap : ℕ) (h₁ : base₀ ≤ cap) (h₂ : N₀ ≤ cap) (h₃ : (factor₀+1)*cut ≤ cap)
    (h₄ : jetDegree ≤ cap) (h₅ : gridDenominator row col r f a ≤ cap)
    (fieldCost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ charge / 3)
    (hqcost : (q : ℝ) ≤ charge / 3)
    (denCost : (t : ℝ) * (envCost / Real.log 2 + jetLength factor₀ cut degree₀ jetDegree * Real.logb 2 (cap : ℝ)) ≤ charge / 3)
    (tolerance : ℝ) (htolerance : 0 ≤ tolerance)
    (hnear : jetBudget r (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) *
      ((Fintype.card (Col I J) : ℝ)^(2*r) * (frameBudget row col U (t*d+1))^(2*r) * radius) ≤ η - tolerance)
    (hbad : ((Finset.univ.filter (fun σ => ¬ pairedProlongation (F := F) L σ)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)))) *
        (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree)) ^ t) ≤
        (2 : ℝ) ^ (gain * rad ^ (br - 1)))
    (hpaid : ((Finset.univ.filter (pairedProlongation (F := F) L)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)))) *
        (t * η * (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(gain * rad ^ dr) + 2 * gain * rad ^ (br - 1)))
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ i j, A i j ∈ (Q484.Upper.nodeRing F) m)
    {Γ : Type*} (plane : PlanarInput Γ)
    (huₜ : t = u^100)
    (hq' : (m:ℝ) * (4 * (u:ℝ)^102) ≤ q)
    (hs : 0 < m₀*s₀)
    (hwidth : 0 < (Fintype.card (sliceData h m₀ N₂ s₀)))
    (α β : ℝ)
    (σ₀ : F →ₐ[ℚ] ℂ) (M realError : ℝ)
    (realErr : ‖traceVector (stationTarget h m₀ N₂ s₀ t) - traceVector (fun ij => (σ₀ (mult⁻¹ * pathTensor A ij.1 ij.2)).re)‖ ≤ realError)
    (hsz : ∀ σ, ‖embeddedArray (fun ij : (Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)) => mult⁻¹ * pathTensor A ij.1 ij.2) σ‖ ≤ M)
    (herr : realError + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M ≤ α)
    (slots tailBits : ℝ)
    (count : ((primesOverFinset place (𝓞 F)).card : ℝ) *
      Fintype.card (MarkParam I J → Fin (t*d+1)) ≤ (2 : ℝ)^slots)
    (first : -(gain * rad ^ br) + gain * rad ^ (br - 1) + slots + 1 ≤ -tailBits)
    (second : -(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)
      + slots + 1 ≤ -tailBits)
    (room : α + (2 : ℝ)^(-tailBits) + β ≤ (2:ℝ)^(-((u:ℝ)^350)))
    (size : ((m₀*s₀ : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) ≤ (u:ℝ)/2)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ))]
    {E₀ : ℝ} {target : Option ℝ} {power : ℕ} {K₀ C₀ : ℝ}
    {S : AddSubgroup ((Fin k → Fin d₀) → ZMod (m^k))}
    {g : (Matrix (Fin d₀) (Fin d₀) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d₀) → ℂ}
    {Ξ F₀ : Type} [Field F₀] {τ : F₀ →+* ℂ}
    {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀] {letters : Ξ → Matrix Y₀ Y₀ F₀}
    (hlocal : LocalizedLetters (deg i) E₀ target power K₀ C₀ S g direction τ Y₀ letters h m₀ N₂ s₀)
    (hprice : gain * rad ^ (br + cr + 2) ≤ (m:ℝ)^12)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hgrid : ∀ j : MarkParam I J → Fin (t*d+1), ‖gridTensor row col r U f a (some j)‖ + radius ≤ bound)
    (hreg : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ (j : MarkParam I J → Fin (t*d+1)) (φ : F →ₐ[L] ℂ)
        (y : MarkPower I J r), ‖y‖ ≤ bound →
        ∃ ca ci : ℕ, physicalTileShape m (deg i) d₀ k ca ci ∧
        RegisterModel (Fin h) (Fin ci) h m₀ N₂ s₀ ca (m^11)
          ⌊(Fintype.card Y₀:ℝ)/stationWeight (smoothR m) (initial i)⌋₊
          ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^((m:ℝ)^12)) tolerance
          (Matrix.of fun l z => correctedSite row col r a (φ.restrictScalars ℚ)
            U modulus hmodulus (canonicalFrame U hu₁) hu₁ j (P v l z) y))
    (pathBudget : let ρ := ⌊(Fintype.card Y₀:ℝ)/stationWeight (smoothR m) (initial i)⌋₊
      let digits := m^14
      let entryCap := (2:ℝ)^((m:ℝ)^13)
      ∀ copies rep : ℕ, 0 < copies → 0 < rep → 0 < h →
      Real.logb 2 ((copies:ℝ)*rep*h) ≤ ((m₀*s₀:ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) + 1/(u:ℝ)^201 →
      (ρ:ℝ)/((copies:ℝ)*rep*h) ≤ ((u:ℝ)^500)⁻¹ →
    let s := m₀*s₀
    let X := sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀
    let Y := sliceEndpoint h m₀ N₂ s₀
    let K := ↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ)
    let State := Fin copies × (Fin rep × Fin h)
    let deg := 1 + t*(2 + 2*s)
    let mass := (Fintype.card K : ℝ) * (Fintype.card (StationPath s State (State ⊕ Fin ρ)) : ℝ)^t
    m ≤ digits * deg ∧
    Fintype.card (PairedIndex digits deg K) ≤ 2^u ∧
    Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((deg : ℝ) * (2 / (2 : ℝ)^digits) * entryCap^deg))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (digits : ℝ) + 1))^deg) / (2 : ℝ)^m) ≤ β), CMMatrixBatch row col r f a x U W Φ radius t d := by
  filter_upwards [commonPhysicalCorrected hm hdegree hscale hlg hk hd hpositive initial hinitial,
    hm.eventually (eventually_ge_atTop 2)] with i dim hm₂
  intro m u h m₀ N₂ s₀ Base _ _ _ p _ place _ _ E
    _ _ x emb t d P V _ n₀ idx shift D eqD
    T corr Term series c₀ cut jetDegree hdeg degD hp₀ degree A B bits
    height hh hB hbits entryBound pair q e den hden hheight mult hmult hc
    L _ _ _ _ _ imag hi _ gain rad br cr dr
    charge hg hr hbase hcost fw U ha W Φ radius read polar modulus
    hmodulus v₁ z₁ hu₁ D₁ l₁ k₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ hL₁
    prev hW₁ stable hrad₁ η hη hη' ht base₀ N₀ factor₀ degree₀ hbase₀ hN₀
    envCost env integral₀ cap h₁ h₂ h₃ h₄ h₅ fieldCost hqcost denCost tolerance htolerance
    hnear hbad hpaid hint Γ plane huₜ hq' hs hwidth α β σ₀ M
    realError realErr hsz herr slots tailBits count first second room size _ E₀ target
    power K₀ C₀ S g direction Ξ F₀ _ τ Y₀ _ _ letters
    hlocal hprice bound hbound hgrid hreg pathBudget
  have hcommon := dim.2 hlocal row col r f a U hu₁ modulus hmodulus
    (t*d+1) (primesOverFinset place (𝓞 F)) P bound tolerance
    ((2:ℝ)^(gain*rad^(br+cr+2))) radius hbound hgrid hreg
  obtain ⟨hcap,hle,hw,hw',hregister⟩ := registerEntryBounds hm₂ hprice
  exact cm_receive_price_uniform row col r f a h m₀ N₂ s₀ p place x emb t d P n₀ idx shift D eqD T corr
    series c₀ cut jetDegree hdeg degD hp₀ degree A B bits height hh hB hbits entryBound pair
    q e den hden hheight mult hmult hc
    imag hi gain rad br cr dr charge hg hr
    hbase hcost fw U ha W Φ radius read polar modulus hmodulus v₁ z₁ hu₁ D₁ l₁ k₁ j₁ H₁ ε₁
    hl₁ hk₁ hk₂ hL₁ prev hW₁ stable hrad₁ η hη hη' ht base₀ N₀ factor₀ degree₀ hbase₀ hN₀
    envCost env integral₀ cap h₁ h₂ h₃ h₄ h₅ fieldCost hqcost denCost tolerance htolerance hnear hbad hpaid hint  plane
    u m dim.1 huₜ (show 0 < m by unfold m; omega) hq' hs hwidth α β σ₀ M realError realErr hsz herr slots tailBits
    count first second room size (m^14) ((2:ℝ)^((m:ℝ)^13)) hcap _ hle hw hw'
    _ _ hregister hcommon pathBudget
end
end Q484.HeightGrid

