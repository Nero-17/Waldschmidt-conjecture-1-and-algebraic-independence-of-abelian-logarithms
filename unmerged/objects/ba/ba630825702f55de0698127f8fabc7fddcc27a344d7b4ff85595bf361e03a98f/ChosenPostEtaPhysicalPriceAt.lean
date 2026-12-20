import Q484.HeightFull.ChosenMatrixBatchAt
import Q484.HeightFull.ChosenPostPairedPhysicalPriceAt

import Q484.SignedFull.PhysicalEtaData
namespace Q484.HeightGrid.Direct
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
private theorem eta_charge_at {m u q : ℕ} {charge : ℝ}
    (hu : 2 ≤ u) (hm : 1 ≤ m) (hq' : (m:ℝ) * (4*(u:ℝ)^102) ≤ q) (hqcost : (q:ℝ) ≤ charge/3) :
    (u:ℝ) ≤ charge/3 := by
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hh : (u:ℝ) ≤ (u:ℝ)^102 := by
    simpa using pow_le_pow_right₀ hu' (show 1 ≤ 102 by decide)
  exact le_trans (by linarith only [hu',hh] : (u:ℝ) ≤ 4*(u:ℝ)^102)
    ((le_mul_of_one_le_left (by positivity) hm').trans (hq'.trans hqcost))

theorem chosen_receive_eta_physical_at {seq : ℕ → ℕ} {deg : ℕ → ℝ}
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

    ∀ {F : Type} [Field F] [NumberField F] (h m₀ N₂ s₀ : ℕ) {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (x : ∀ v, MarkParam I J → receiveField F p place v)
    (d : ℕ) (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
    (hdGrid : d ≤ m^eD)
    (P : Ideal (RingOfIntegers F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MvPolynomial (MarkParam I J) F)
    (cut jetDegree q : ℕ)
    (A : Matrix (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) (sliceEndpoint h m₀ N₂ s₀) F)
    (mult : F) {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    [DecidablePred (pairedProlongation (F := F) L)]
    (gain rad br cr dr : ℝ) (hg : 0 < gain) (hr : 2 ≤ rad)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ) (modulus : ℂ) (hmodulus : modulus ≠ 0) (hu₁ : U.det ≠ 0)
    (k₁ : ℕ) (hrad₁ : radius = ((2:ℝ)^(k₁^4))⁻¹)
    (charge : ℝ) (hcost : charge ≤ gain * rad ^ (br - 1)) (hqcost : (q : ℝ) ≤ charge / 3)
    (precision : ℝ)
    (res : matrixResidualAt (L := L) row col r f a p place x t d cut jetDegree q A mult U W Φ radius ((2:ℝ)^(-2*(gain*rad^dr))) ((2:ℝ)^(-precision)) gain rad br cr dr modulus hmodulus hu₁ P)
    (p₀ c ℓ J₀ A₀ q₀ c₁ j : ℝ) (hbr : br ≤ dr)
    (hP : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ σ i j, ∑ w, nodeMass σ 1 (P v i j w) ≤ (2 : ℝ)^p₀)
    (hC : ∀ σ w, nodeMass σ 1 (coefficients row col r f a F w) ≤ (2 : ℝ)^c)
    (hL : ((t*d+1:ℕ) : ℝ) ≤ (2 : ℝ)^ℓ) (hJ : p₀ + ℓ*((cut+jetDegree:ℕ):ℝ) ≤ J₀)
    (hA : 1 + max 0 (J₀ + (c + ℓ * fixedDegree row col r f a)) ≤ A₀)
    (hframe : ∀ x y, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) 1 ((shearPoly row col).adjugate x k) *
      ‖(samplePeriodMatrix I J U)⁻¹ k y‖ ≤ (2 : ℝ)^q₀)
    (hcard : (Fintype.card (Col I J) : ℝ) ≤ (2 : ℝ)^c₁)
    (hj : J₀ + (c₁ + (q₀ + ℓ * frameDegree row col)) * ((2*r : ℕ) : ℝ) ≤ j)
    (hspace : 3 * ((t:ℝ) * (u+A₀)) ≤ 2 * (gain * rad ^ (br - 1)))
    (hframeCost : j ≤ 2 * (gain * rad ^ (br - 1)))
    (hkPrec : 3 * (gain * rad ^ dr) + 1 ≤ (k₁:ℝ)^4)
    (hp : 2 * (gain * rad ^ dr) + 1 ≤ precision)
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ i j, A i j ∈ (Q484.Upper.nodeRing F) m)
    {Γ : Type*} (plane : PlanarInput Γ)
    (hq' : (m:ℝ) * (4 * (u:ℝ)^102) ≤ q)
    (hs : 0 < m₀*s₀)
    (hwidth : 0 < (Fintype.card (sliceData h m₀ N₂ s₀)))
    (σ₀ : F →ₐ[ℚ] ℂ) (M realError : ℝ)
    (realErr : ‖traceVector (stationTarget h m₀ N₂ s₀ t) - traceVector (fun ij => (σ₀ (mult⁻¹ * pathTensor A ij.1 ij.2)).re)‖ ≤ realError)
    (hsz : ∀ σ, ‖embeddedArray (fun ij : (Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)) => mult⁻¹ * pathTensor A ij.1 ij.2) σ‖ ≤ M)
    (herr : realError + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M ≤ (2:ℝ)^(-((u:ℝ)^399)))
    (first : -(gain * rad ^ br) + gain * rad ^ (br - 1) + (u:ℝ) + 1 ≤ -((u:ℝ)^400))
    (second : -(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)
      + (u:ℝ) + 1 ≤ -((u:ℝ)^400))
    (size : ((m₀*s₀ : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) ≤ (u:ℝ)/2)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ))]
    {E₀ : ℝ} {target : Option ℝ} {power : ℕ} {K₀ Cside C₀ : ℝ}
    {S : AddSubgroup ((Fin k → Fin d₀) → ZMod (m^k))}
    {g : (Matrix (Fin d₀) (Fin d₀) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d₀) → ℂ}
    {Ξ F₀ : Type} [Field F₀] {τ : F₀ →+* ℂ}
    {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀] {letters : Ξ → Matrix Y₀ Y₀ F₀}
    (hlocal : Q484.CompareFull.Split.LocalizedLetters (deg i) E₀ target power K₀ Cside C₀ S g direction τ Y₀ letters h m₀ N₂ s₀)
    (hprice : gain * rad ^ (br + cr + 2) ≤ (m:ℝ)^12)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hgrid : ∀ j : MarkParam I J → Fin (t*d+1), ‖gridTensor row col r U f a (some j)‖ + radius ≤ bound)
    (hreg : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ (j : MarkParam I J → Fin (t*d+1)) (φ : F →ₐ[L] ℂ)
        (y : MarkPower I J r), ‖y‖ ≤ bound →
        ∃ ca ci : ℕ, physicalTileShape m (deg i) d₀ k ca ci ∧
        RegisterModel (Fin h) (Fin ci) h m₀ N₂ s₀ ca (m^11)
          ⌊(Fintype.card Y₀:ℝ)/stationWeight (smoothR m) (initial i)⌋₊
          ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^(-precision))
          (Matrix.of fun l z => correctedSite row col r a (φ.restrictScalars ℚ)
            U modulus hmodulus (canonicalFrame U hu₁) hu₁ j (P v l z) y)), ReceivingBatchAt (F:=F) row col r f a p place x U W Φ radius t d := by
  have paper := floor_scale hm hdegree hscale hlg
  have hk' : 0 < k := by omega
  filter_upwards [chosen_receive_paired_physical_at row col r f a hm hdegree hscale hlg hk hd hpositive initial hinitial eF eD BF,
    Q484.Main.word_field_size paper hk' eF BF,
    ((U_top hk').comp hm).eventually (eventually_ge_atTop 2),
    hm.eventually (eventually_ge_atTop 1)] with i recv field hu hm₁
  intro m u t F _ _ h m₀ N₂ s₀ Base _ _ _ p _ place _ _ x d hfield hdGrid P cut jetDegree q A mult L _ _ _ _ _ _ gain rad br cr dr hg hr U W Φ radius modulus hmodulus hu₁ k₁ hrad₁ charge hcost hqcost precision res p₀ c ℓ J₀ A₀ q₀ c₁ j hbr
    hP hC hL hJ hA hframe hcard hj hspace hframeCost hkPrec hp hint Γ plane hq' hs hwidth σ₀ M
    realError realErr hsz herr first second size _ E₀ target
    power K₀ Cside C₀ S g direction Ξ F₀ _ τ Y₀ _ _ letters
    hlocal hprice bound hbound hgrid hreg
  have hu : 2 ≤ u := hu
  have hu₁' : 1 ≤ u := le_trans (by decide : 1 ≤ 2) hu
  have ht : 0 < t := pow_pos hu₁' 100
  have fieldCost := (field F hfield).2.trans (eta_charge_at hu hm₁ hq' hqcost)
  obtain ⟨hη,hη',hnear,hbad,hpaid⟩ := physicalEtaData row col r f a place t d P (L := L)
    U cut jetDegree k₁ hg hr hbr hu₁' hcost hwidth size fieldCost hP hC hL hJ hA hframe hcard hj
    hspace hframeCost hkPrec hp
  rw [← hrad₁] at hnear
  exact recv (F:=F) (L:=L) (Y₀:=Y₀) (E₀:=E₀) (target:=target) (power:=power) (K₀:=K₀) (Cside:=Cside) (C₀:=C₀) (S:=S) (g:=g) (direction:=direction) (Ξ:=Ξ) (F₀:=F₀) (τ:=τ) (letters:=letters) h m₀ N₂ s₀ p place x d hfield hdGrid P cut jetDegree q A mult gain rad br cr dr hg hr U W Φ radius modulus hmodulus hu₁ _ _ res hnear hbad hpaid hint  plane
    hq' hs hwidth σ₀ M realError realErr hsz herr first second size hlocal hprice bound hbound hgrid hreg
end
end Q484.HeightGrid.Direct




