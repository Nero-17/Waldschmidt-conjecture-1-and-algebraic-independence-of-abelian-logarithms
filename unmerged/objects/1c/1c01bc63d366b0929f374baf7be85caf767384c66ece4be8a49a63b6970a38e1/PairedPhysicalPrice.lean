import Q484.SignedFull.PhysicalPrice
import Q484.SignedFull.PhysicalPairedBudget
import Q484.TraceFull.FloorScale
namespace Q484.HeightGrid
open Q484.Signed Q484.Upper Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)



open Q484.Corners Q484.General Q484.TraceFull Q484.ExtensionsFull Q484.MovingCompare Q484.TraceNext Q484.CompareFull Q484.Quant Q484.Scales Filter Asymptotics
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
private theorem paired_room {u : ℕ} (hu : 2 ≤ u) :
    (2:ℝ)^(-((u:ℝ)^400)) + (2:ℝ)^(-((u:ℝ)^400)) + (2:ℝ)^(-((u:ℝ)^400)) ≤
      (2:ℝ)^(-((u:ℝ)^350)) := by
  have hu' : 2 ≤ (u:ℝ) := by exact_mod_cast hu
  have h₁ : 2 ≤ (u:ℝ)^350 := hu'.trans (by
    simpa using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ u) (show 1 ≤ 350 by decide))
  have h₂ := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ u) (show 351 ≤ 400 by decide)
  rw [show (351:ℕ)=350+1 by decide,pow_succ] at h₂
  have he : 2 + -((u:ℝ)^400) ≤ -((u:ℝ)^350) := by nlinarith
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_two] at hh
  linarith [show 0 < (2:ℝ)^(-((u:ℝ)^400)) by positivity]

private theorem paired_count {F Base L P : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [Field L] [NumberField L]
    [Algebra L F] [Algebra L ℂ] [Fintype P] [DecidableEq P] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    (t d u : ℕ)
    (hkcard : Fintype.card (↥(primesOverFinset place (𝓞 F)) × (P → Fin (t*d+1)) × (F →ₐ[L] ℂ)) ≤ 2^u) :
    ((primesOverFinset place (𝓞 F)).card : ℝ) * Fintype.card (P → Fin (t*d+1)) ≤ (2:ℝ)^(u:ℝ) := by
    rw [Real.rpow_natCast]
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe] at hkcard
    have hp : 0 < Fintype.card (F →ₐ[L] ℂ) := by rw [AlgHom.card]; exact Module.finrank_pos
    have hc := (Nat.mul_le_mul_left (primesOverFinset place (𝓞 F)).card (Nat.le_mul_of_pos_right
      (Fintype.card (P → Fin (t*d+1))) hp)).trans hkcard
    exact_mod_cast hc

private theorem paired_charge {m u q : ℕ} {charge : ℝ}
    (hu : 2 ≤ u) (hm : 1 ≤ m) (hq' : (m:ℝ) * (4*(u:ℝ)^102) ≤ q) (hqcost : (q:ℝ) ≤ charge/3) :
    (u:ℝ) ≤ charge/3 := by
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hh : (u:ℝ) ≤ (u:ℝ)^102 := by
    simpa using pow_le_pow_right₀ hu' (show 1 ≤ 102 by decide)
  exact le_trans (by linarith only [hu',hh] : (u:ℝ) ≤ 4*(u:ℝ)^102)
    ((le_mul_of_one_le_left (by positivity) hm').trans (hq'.trans hqcost))

theorem cm_receive_paired_physical {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdegree : Tendsto deg atTop atTop)
    (hscale : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k d₀ : ℕ} (hk : 2 ≤ k) (hd : 0 < d₀) (hpositive : 0 < exponent d₀ k)
    (initial : ℕ → ℝ)
    (hinitial : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (seq i):ℝ)^(-c)))
    (eF eD : ℕ) (BF : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    let t := u^100

    ∀ (h m₀ N₂ s₀ : ℕ) {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {E : Type} [Field E] [CharZero E] (x : MarkParam I J → E)
    (emb : ∀ v, E →ₐ[ℚ] receiveField F p place v)
    (d : ℕ) (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
    (hdGrid : d ≤ m^eD)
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
    (base₀ N₀ factor₀ degree₀ : ℕ) (hbase₀ : 0 < base₀) (hN₀ : 0 < N₀)
    (envCost : ℝ)
    (env : Q484.Local.jointEnvelope (fun z => ∃ v ∈ primesOverFinset place (𝓞 F),
      ∃ i j d, (shift v i j).coeff d = z) envCost)
    (integral₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      (series v i j w).integralTerms c₀ base₀ N₀ factor₀ cut degree₀ jetDegree)

    (cap : ℕ) (h₁ : base₀ ≤ cap) (h₂ : N₀ ≤ cap) (h₃ : (factor₀+1)*cut ≤ cap)
    (h₄ : jetDegree ≤ cap) (h₅ : gridDenominator row col r f a ≤ cap)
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
    (hq' : (m:ℝ) * (4 * (u:ℝ)^102) ≤ q)
    (hs : 0 < m₀*s₀)
    (hwidth : 0 < (Fintype.card (sliceData h m₀ N₂ s₀)))
    (σ₀ : F →ₐ[ℚ] ℂ) (M realError : ℝ)
    (realErr : ‖traceVector (stationTarget h m₀ N₂ s₀ t) - traceVector (fun ij => (σ₀ (mult⁻¹ * pathTensor A ij.1 ij.2)).re)‖ ≤ realError)
    (hsz : ∀ σ, ‖embeddedArray (fun ij : (Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)) => mult⁻¹ * pathTensor A ij.1 ij.2) σ‖ ≤ M)
    (herr : realError + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M ≤ (2:ℝ)^(-((u:ℝ)^400)))
    (first : -(gain * rad ^ br) + gain * rad ^ (br - 1) + (u:ℝ) + 1 ≤ -((u:ℝ)^400))
    (second : -(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)
      + (u:ℝ) + 1 ≤ -((u:ℝ)^400))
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
            U modulus hmodulus (canonicalFrame U hu₁) hu₁ j (P v l z) y)), CMMatrixBatch row col r f a x U W Φ radius t d := by
  have paper := floor_scale hm hdegree hscale hlg
  have hk' : 0 < k := by omega
  filter_upwards [cm_receive_physical (F:=F) row col r f a hm hdegree hscale hlg hk hd hpositive initial hinitial,
    physicalPairedBudget paper hk' eF eD BF (MarkParam I J),
    pricePairedIndex paper hk' eF eD BF (MarkParam I J),
    Q484.Main.word_field_size paper hk' eF BF,
    ((U_top hk').comp hm).eventually (eventually_ge_atTop 2),
    hm.eventually (eventually_ge_atTop 1)] with i recv path paired field hu hm₁
  intro m u t h m₀ N₂ s₀ Base _ _ _ p _ place _ _ E
    _ _ x emb d hfield hdGrid P V _ n₀ idx shift D eqD
    T corr Term series c₀ cut jetDegree hdeg degD hp₀ degree A B bits
    height hh hB hbits entryBound pair q e den hden hheight mult hmult hc
    L _ _ _ _ _ imag hi _ gain rad br cr dr
    charge hg hr hbase hcost fw U ha W Φ radius read polar modulus
    hmodulus v₁ z₁ hu₁ D₁ l₁ k₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ hL₁
    prev hW₁ stable hrad₁ η hη hη' base₀ N₀ factor₀ degree₀ hbase₀ hN₀
    envCost env integral₀ cap h₁ h₂ h₃ h₄ h₅ hqcost denCost tolerance htolerance
    hnear hbad hpaid hint Γ plane hq' hs hwidth σ₀ M
    realError realErr hsz herr first second size _ E₀ target
    power K₀ C₀ S g direction Ξ F₀ _ τ Y₀ _ _ letters
    hlocal hprice bound hbound hgrid hreg
  have hu : 2 ≤ u := hu
  have hu₁' : 1 ≤ u := le_trans (by decide : 1 ≤ 2) hu
  have ht : 0 < t := pow_pos hu₁' 100
  have fieldCost := (field F hfield).2.trans (paired_charge hu hm₁ hq' hqcost)
  have count := paired_count (F:=F) (L:=L) (P:=MarkParam I J) place t d u
    (paired F Base L p place d 0 hfield hdGrid (Nat.zero_le _)).1
  have bh := path F Base L p place d (ρ:=⌊(Fintype.card Y₀:ℝ)/stationWeight (smoothR m) (initial i)⌋₊) hfield hdGrid hwidth size
  exact recv (L:=L) (Y₀:=Y₀) (E₀:=E₀) (target:=target) (power:=power) (K₀:=K₀) (C₀:=C₀) (S:=S) (g:=g) (direction:=direction) (Ξ:=Ξ) (F₀:=F₀) (τ:=τ) (letters:=letters) h m₀ N₂ s₀ p place x emb t d P n₀ idx shift D eqD T corr
    series c₀ cut jetDegree hdeg degD hp₀ degree A B bits height hh hB hbits entryBound pair
    q e den hden hheight mult hmult hc
    imag hi gain rad br cr dr charge hg hr
    hbase hcost fw U ha W Φ radius read polar modulus hmodulus v₁ z₁ hu₁ D₁ l₁ k₁ j₁ H₁ ε₁
    hl₁ hk₁ hk₂ hL₁ prev hW₁ stable hrad₁ η hη hη' ht base₀ N₀ factor₀ degree₀ hbase₀ hN₀
    envCost env integral₀ cap h₁ h₂ h₃ h₄ h₅ fieldCost hqcost denCost tolerance htolerance hnear hbad hpaid hint  plane
    rfl hq' hs hwidth ((2:ℝ)^(-((u:ℝ)^400))) ((2:ℝ)^(-((u:ℝ)^400))) σ₀ M realError realErr hsz herr (u:ℝ) ((u:ℝ)^400) count first second
    (paired_room hu) size hlocal hprice bound hbound hgrid hreg
    bh
end
end Q484.HeightGrid
