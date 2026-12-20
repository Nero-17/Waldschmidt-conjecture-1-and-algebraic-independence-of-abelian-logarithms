import Q484.HeightFull.ChosenMatrixBatchAt
import Q484.HeightFull.ChosenTracePriceAt

import Q484.HeightFull.ChosenCoefficientBits
import Q484.SignedFull.DirectChosenFrame
import Q484.SignedFull.DirectChosenFrameFixed
import Q484.SignedFull.StationTracePrice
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
open Q484.Signed.Direct
theorem chosen_trace_scale_at {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k d₀ : ℕ} (hk : 2 ≤ k) (hd : 0 < d₀) (hpositive : 0 < exponent d₀ k)
    (initial : ℕ → ℝ)
    (hinitial : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (seq i):ℝ)^(-c)))
    (eF eD D₁ : ℕ) (BF cW : ℝ) {α b : ℝ} (ha : 0 < α)
    (he : α/2 ≤ 2*exponent d₀ k) (hb : 0 ≤ b)
    (U : Matrix (Fin 2) (Fin 2) ℂ) {L : Type} [Field L] [NumberField L] [Algebra L ℂ] :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    let t := u^100
    let q := upperQ α m (Δ i)
    let rad := smoothR m
    let P₀ := (m:ℝ)*(Δ i:ℝ)^(2*exponent d₀ k)
    let gain := P₀*rad^(b+4)
    let precision := P₀*rad^(b+4+6)
    let radius := ((2:ℝ)^(m^4))⁻¹
    ∀ {F : Type} [Field F] [NumberField F] (h m₀ N₂ s₀ : ℕ) {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (x : ∀ v, MarkParam I J → receiveField F p place v)
    (d : ℕ) (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
    (hdGrid : d ≤ m^eD)
    (P : Ideal (RingOfIntegers F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MvPolynomial (MarkParam I J) F)
    (jetDegree : ℕ) (hjet : (jetDegree:ℝ) ≤ P₀*rad^b) (hLen : t*d+1 ≤ m^D₁)
    (A : Matrix (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) (sliceEndpoint h m₀ N₂ s₀) F)
    (mult : F) [Algebra L F] [FiniteDimensional L F]
    [DecidablePred (pairedProlongation (F := F) L)]
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (modulus : ℂ) (hmodulus : modulus ≠ 0) (hu₁ : U.det ≠ 0)
    (res : matrixResidualAt (L := L) row col r f a p place x t d 0 jetDegree q A mult U W Φ radius ((2:ℝ)^(-2*(gain*rad^(5:ℝ)))) ((2:ℝ)^(-precision)) gain rad 1 1 5 modulus hmodulus hu₁ P)
    (hP : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ σ i j, ∑ w, nodeMass σ 1 (P v i j w) ≤ (2 : ℝ)^(P₀*rad^b))
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ i j, A i j ∈ (Q484.Upper.nodeRing F) m)
    {Γ : Type*} (plane : PlanarInput Γ)
    (hs : 0 < m₀*s₀)
    {Index : Type} [Fintype Index] [DecidableEq Index] {width : ℕ} {W₀ R : ℝ}
    (ops : Fin (m₀*s₀) × Bool → Matrix Index Index F)
    (out : Matrix (sliceEndpoint h m₀ N₂ s₀) Index F)
    (input : Matrix Index (sliceEndpoint h m₀ N₂ s₀) F)
    (σ₀ : F →ₐ[ℚ] ℂ) (w : (Fin (m₀*s₀) → Fin 2) ≃ sliceWords m₀ s₀)
    (e : Fin width ≃ sliceData h m₀ N₂ s₀)
    (grid : GridInput σ₀ (sliceK ops word out input ∘ gridIndex w e) u (W₀*R))
    (hwidth : W₀*R ≤ (m:ℝ)*rad^cW)
    (z : F) (hz : z ≠ 0)
    (mat : A = z • sliceMatrix ops word out input) (hmul : mult = z^t)
    (size : ((m₀*s₀ : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) ≤ (u:ℝ)/2)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ))]
    {E₀ : ℝ} {target : Option ℝ} {power : ℕ} {K₀ Cside C₀ : ℝ}
    {S : AddSubgroup ((Fin k → Fin d₀) → ZMod (m^k))}
    {g : (Matrix (Fin d₀) (Fin d₀) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d₀) → ℂ}
    {Ξ F₀ : Type} [Field F₀] {τ : F₀ →+* ℂ}
    {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀] {letters : Ξ → Matrix Y₀ Y₀ F₀}
    (hlocal : Q484.CompareFull.Split.LocalizedLetters (Δ i:ℝ) E₀ target power K₀ Cside C₀ S g direction τ Y₀ letters h m₀ N₂ s₀)
    (hreg : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ (j : MarkParam I J → Fin (t*d+1)) (φ : F →ₐ[L] ℂ)
        (y : MarkPower I J r), ‖y‖ ≤ chosenGridBound r U f a (t*d+1) →
        ∃ ca ci : ℕ, physicalTileShape m (Δ i:ℝ) d₀ k ca ci ∧
        RegisterModel (Fin h) (Fin ci) h m₀ N₂ s₀ ca (m^11)
          ⌊(Fintype.card Y₀:ℝ)/stationWeight (smoothR m) (initial i)⌋₊
          ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^(-precision))
          (Matrix.of fun l z => correctedSite row col r a (φ.restrictScalars ℚ)
            U modulus hmodulus (canonicalFrame U hu₁) hu₁ j (P v l z) y)), ReceivingBatchAt (F:=F) row col r f a p place x U W Φ radius t d := by
  have hk' : 0 < k := by omega
  have he₀ : 0 ≤ 2*exponent d₀ k := by positivity
  filter_upwards [chosen_receive_trace_physical_at row col r f a scale.m_top
    (tendsto_natCast_atTop_atTop.comp scale.D_top) scale.log_R scale.log_D hk hd hpositive initial hinitial eF eD BF,
    chosen_station_scale scale hk' ha he hb (Module.finrank ℚ L),
    chosen_frame_budget scale hk' he₀ hb D₁ (fixedDegree row col r f a) (frameDegree row col) r,
    chosenFrameFixed row col r U f a scale.m_top,
    chosenCoefficientEventually row col r f a (smooth_top.comp scale.m_top),
    stationTracePrice scale hk' ha cW eF BF,
    ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop 2)] with i recv st frame fx coef tr hu
  intro m u t q rad P₀ gain precision radius F _ _ h m₀ N₂ s₀ Base _ _ _ p _ place _ _ x d hfield hdGrid
    P jetDegree hjet hLen A mult _ _ _ W Φ modulus hmodulus hu₁ res hP hint Γ plane hs Index _ _ width W₀ R
    ops out input σ₀ w e grid hwidth z hz mat hmul size _ E₀ target power K₀ Cside C₀ S g direction Ξ F₀ _ τ Y₀ _ _ letters hlocal hreg
  obtain ⟨_,_,hq',hqcost,_,hr,_,hg,_,hcost,hkPrec,hp,hprice,first,second⟩ := st
  obtain ⟨hL,hJ,hA,hj,hspace,hframeCost⟩ := frame d jetDegree hLen hjet
  obtain ⟨hframe,hcard,_⟩ := fx
  obtain ⟨hc₀,hqa⟩ := tr (F:=F) (W:=W₀*R) hfield hwidth
  exact recv (F:=F) (L:=L) (Y₀:=Y₀) (E₀:=E₀) (target:=target) (power:=power) (K₀:=K₀) (Cside:=Cside)
    (C₀:=C₀) (S:=S) (g:=g) (direction:=direction) (Ξ:=Ξ) (F₀:=F₀) (τ:=τ) (letters:=letters)
    h m₀ N₂ s₀ p place x d hfield hdGrid P 0 jetDegree q A mult gain rad 1 1 5 hg
    (le_trans (by norm_num : (2:ℝ) ≤ 8) hr) U W Φ radius modulus hmodulus hu₁ m rfl _ hcost hqcost precision
    res _ _ _ _ _ _ _ _ (by norm_num) hP (coef F) hL hJ hA hframe hcard hj hspace hframeCost hkPrec hp
    hint plane hq' hs ops out input σ₀ w e grid hu hc₀ hqa z hz mat hmul first second size hlocal hprice hreg

#print axioms chosen_trace_scale_at
end
end Q484.HeightGrid.Direct

