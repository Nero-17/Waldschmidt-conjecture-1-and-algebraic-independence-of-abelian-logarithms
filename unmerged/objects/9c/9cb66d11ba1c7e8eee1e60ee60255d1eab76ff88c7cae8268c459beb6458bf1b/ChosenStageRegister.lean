import Q484.HeightFull.ChosenOrbitRegister
import Q484.SignedFull.DirectOrbitWave
import Q484.HeightFull.ChosenOrbitDataAt
namespace Q484.HeightGrid.Direct
open Q484.Signed Q484.Upper Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J : Type}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)



open Q484.Corners Q484.General Q484.TraceFull Q484.ExtensionsFull Q484.MovingCompare Q484.TraceNext Q484.CompareFull Q484.Quant Q484.Scales Filter Asymptotics
set_option maxHeartbeats 12500000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
open Q484.Signed.Direct
open Q484.ReceivingFull
set_option backward.isDefEq.respectTransparency true
include row col r f a in
theorem chosenStageRegister {seq degrees : ℕ → ℕ} (scale : PaperScale seq degrees)
    {k d₀ : ℕ} (hk : 2 ≤ k) (hdim : 0 < d₀) (ha : 0 < exponent d₀ k)
    {Cside C₁ : ℝ} (hside : 0 ≤ Cside) (hC : 0 ≤ C₁)
    (loss : ℝ) (power : ℕ) {heightLoss : ℕ → ℝ}
    (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (degrees i : ℝ)))
    (b : ℝ) {c z E : ℝ}
    (hc₀ : ((2*(k+65):ℕ):ℝ) ≤ c) (hc : 0 < c) (hz : 41 ≤ z)
    (hz₀ : 10*c ≤ z) (hCz : C₁ ≤ z) (hE : 6*z+1 ≤ E) :
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := degrees i
    ∀ (eF eD : ℕ) (BF cW cM cA α₁ : ℝ)
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀) (initial : ℝ)
    {F : Type} [Field F] [NumberField F] [Algebra Base F]
    [Algebra L F] [FiniteDimensional L F] [IsScalarTower ℚ L F] [IsGalois L F]
    [Fintype (F ≃ₐ[L] F)] {Ξ Y : Type} [Fintype Y] [DecidableEq Y]
    {W₀ R prec : ℝ} (Z : Ξ → Matrix Y Y F)
    (o : DirectOrbitWave L (auxU k m) m eF W₀ R prec Z)
    (d : ℕ) (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
    (hdGrid : d ≤ m^eD)

    (incl : ∀ v : ↥(primesOverFinset place (𝓞 F)), E₀ →+* receiveField F p place v)
    (letters : ↥(primesOverFinset place (𝓞 F)) → Ξ → Matrix Y Y (MvPolynomial (MarkParam I J) F))
    {n deg len : ℕ}
    (hdeg : n*(len*deg) + fixedDegree row col r f a ≤ d)
    {den : Ideal (𝓞 F)}
    (hlen : ∀ wt : sliceWords o.n o.l, (word wt).length ≤ n)
    (degBound : ∀ v t i j, (letters v t i j).totalDegree ≤ deg)

    (hl : ∀ t z, (o.digits t z).length ≤ len)
    (hletters : ∀ v t i j, gridIdealClear den (letters v t i j))

    (hden : den ≠ ⊥)
    (M archM : ℝ) (hM : 0 ≤ M) (hdM : (deg:ℝ) ≤ archM)
    (hArch : ∀ v (σ : F →ₐ[ℚ] ℂ) q x, ∑ y, nodeMass σ 1 (letters v q x y) ≤ (2:ℝ)^archM)

    (hbb₁ : 20*W₀ ≤ ((m:ℝ)*(Δ:ℝ)^(2*exponent d₀ k))*(smoothR m)^cA) (harch₁ : archM ≤ ((m:ℝ)*(Δ:ℝ)^(2*exponent d₀ k))*(smoothR m)^cA)
    (hM₀ : M ≤ (m:ℝ)*(smoothR m)^cM)

    (pair : ∀ v l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*(Q484.Scales.precision α₁ m Δ))) (algebraMap F (receiveField F p place v) (Z l i j))
      (eval (incl v ∘ x)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (letters v l i j))))

    (imag : L) (hi : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (fw : Q484.Local.complexBallApproximation F)
    (hdenCost : normalizedLogNorm den / Real.log 2 ≤ ((m:ℝ)*(Δ:ℝ)^(2*exponent d₀ k))*(smoothR m)^cA)
    (hn₁ : n ≤ d₀^k*⌈(X m)^3⌉₊^k*gridS k m) (hl₁₀ : len ≤ k*(k*(3*2^k)))
    {Γ : Type} (plane : PlanarInput Γ)
    (hwidth : W₀*R ≤ (m:ℝ)*(smoothR m)^cW)
    (size : ((o.n*o.l : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData o.H o.n o.N₀ o.l)) ≤ ((auxU k m):ℝ)/2)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin ((auxU k m)^100*d+1)) × (F →ₐ[L] ℂ))]

    [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^k)]
    (hP : 0 ≤ Q484.Scales.precision α₁ m Δ)
    (S : AddSubgroup ((Fin k → Fin d₀) → ZMod (m^k)))
    (hτ : ∀ a : L, o.τ (algebraMap L F a) = algebraMap L ℂ a)
    {H length N₀ steps depth : ℕ}
    (hH : o.H = H) (hn : o.n = length) (hN : o.N₀ = N₀) (hs : o.l = steps)
    (hdepth : (auxU k m)^100*d+1 ≤ m^depth)
    (models : ∀ (v : ↥(primesOverFinset place (𝓞 F))) (g : F ≃ₐ[L] F)
      {grid : ℕ}, 1 ≤ grid → grid ≤ m^depth → ∀ j : MarkParam I J → Fin grid,
      ∃ (g₀ : (Matrix (Fin d₀) (Fin d₀) (ZMod (m^k)))ˣ) (direction : (Fin k → Fin d₀) → ℂ),
        Four (relabelGroup g₀ S) (Δ:ℝ) (heightLoss i) m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ:ℝ) E (some (b+4+6)) power (loss+1) Cside C₁ S g₀ direction
          (orbitEmbedding o.τ g).toRingHom Y
          (fun q => (letters v q).map (eval (fun a => gridNode F (j a)))) H length N₀ steps)
    (hsu : o.n*o.l ≤ auxU k m)
    (hrank : (o.r:ℝ) ≤ initial*Fintype.card Y) (hradius : o.x = gridY m)
    (hlen₀ : 1 ≤ len),
    ChosenOrbitDataAt row col r f a k d₀ eF eD BF cW cM cA E b α₁ p place L x m Δ initial := by
  filter_upwards [chosenOrbitRegister (deg:=fun i => (degrees i:ℝ)) scale.m_top
    (tendsto_natCast_atTop_atTop.comp scale.D_top) scale.log_R scale.log_D hk hdim ha hside hC
    loss power hloss hlog (b+4+6) hc₀ hc hz hz₀ hCz hE I J r] with i price
  intro m Δ eF eD BF cW cM cA α₁ Base _ _ p _ place _ _ _ L _ _ _ E₀ _ _ x initial F _ _ _ _ _ _ _ _
    Ξ Y _ _ W₀ R prec Z o d hfield hdGrid incl letters n deg len hdeg den hlen degBound hl hletters hden
    M archM hM hdM hArch hbb₁ harch₁ hM₀ pair imag hi _ fw hdenCost hn₁ hl₁₀ Γ plane hwidth sz
    _ _ _ hP S hτ H length N₀ steps depth hH hn hN hs hdepth models hsu hrank hradius hlen₀
  refine ChosenOrbitDataAt.mk (den:=den) (DirectOrbitWave.streamOfLetters Z o)
    d hfield hdGrid incl letters hdeg hlen degBound hl hletters hden
    M archM hM hdM hArch hbb₁ harch₁ hM₀ pair imag hi fw hdenCost hn₁ hl₁₀ plane hwidth sz
    power (heightLoss i) (loss+1) Cside C₁ z S hτ ?_ ?_ hsu hrank hradius hlen₀
  · exact price (Base:=L) row col a o.H o.N₀ o.x o.digits (receiveField F p place)
      (fun v => algebraMap F (receiveField F p place v))
      (fun v => incl v ∘ x) letters Z M _ hM hP pair
  · intro v j g
    have h := models v g (Nat.succ_pos _) hdepth j
    rw [← hH,← hn,← hN,← hs] at h
    exact h
#print axioms chosenStageRegister
end
end Q484.HeightGrid.Direct
