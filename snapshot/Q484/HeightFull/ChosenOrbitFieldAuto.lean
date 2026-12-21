import Q484.HeightFull.ChosenOrbitAtField
import Q484.HeightFull.ChosenOrbitRetained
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
theorem chosenOrbitFieldAuto {seq degrees : ℕ → ℕ} (scale : PaperScale seq degrees)
    {k d₀ : ℕ} (hk : 2 ≤ k) (hdim : 0 < d₀) (ha : 0 < exponent d₀ k)
    (budget : ℝ) (power : ℕ) {heightLoss : ℕ → ℝ}
    (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (degrees i : ℝ)))
    (b : ℝ) (d₁ t : ℕ) :
    ∃ C₁ z E : ℝ,
      ((d₁+7+2+8:ℕ):ℝ) ≤ C₁ ∧ 0 ≤ max (E+3) (b+4+6) + 4 ∧
    ∀ B : ℕ, ∃ Cside : ℝ,
      (∀ P R : ℝ, 1 ≤ P → 8 ≤ R →
        let s := ((d₁+7+2+6:ℕ):ℝ) + 1
        let ℓ := ⌈P * R ^ (s + (max (E+3) (b+4+6) + 4) + (t : ℝ) + 70 + ((B:ℝ)+1) + 1)⌉₊
        ((3 * (ℓ * ⌊R⌋₊ ^ 40) : ℕ) : ℝ) ≤ P*R^Cside) ∧
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := degrees i
    ∀ (eF eD : ℕ) (BF cW cM cA α₁ : ℝ)
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (x : MarkParam I J → ℚ_[p]) (initial : ℝ)
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    [Algebra L F] [FiniteDimensional L F] [IsScalarTower ℚ L F] [IsGalois L F]
    [Fintype (F ≃ₐ[L] F)]
    {event : (F ≃ₐ[L] F) → Prop}
    {W₀ R prec : ℝ} (o : OrbitStream event (auxU k m) m eF W₀ R prec)
    (d : ℕ) (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
    (hdGrid : d ≤ m^eD)

    (letters : ↥(primesOverFinset place (𝓞 F)) → o.Ξ → Matrix o.X o.X (MvPolynomial (MarkParam I J) F))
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

    (pair : ∀ v l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*(Q484.Scales.precision α₁ m Δ))) (algebraMap F (receiveField F p place v) (o.Z l i j))
      (eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)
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
    (hp : 0 ≤ Q484.Scales.precision α₁ m Δ)
    (S : AddSubgroup ((Fin k → Fin d₀) → ZMod (m^k)))
    (hτ : ∀ a : L, o.τ (algebraMap L F a) = algebraMap L ℂ a)
    (models : ∀ (v : ↥(primesOverFinset place (𝓞 F))) (j : MarkParam I J → Fin ((auxU k m)^100*d+1)) (g : F ≃ₐ[L] F),
      ∃ (g₀ : (Matrix (Fin d₀) (Fin d₀) (ZMod (m^k)))ˣ) (direction : (Fin k → Fin d₀) → ℂ),
        Four (relabelGroup g₀ S) (Δ:ℝ) (heightLoss i) m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ:ℝ) E (some (b+4+6)) power (budget+1) Cside C₁ S g₀ direction
          (orbitEmbedding o.τ g).toRingHom o.X
          (fun q => (letters v q).map (eval (fun a => gridNode F (j a)))) o.H o.n o.N₀ o.l)
    (hsu : o.n*o.l ≤ (auxU k m))

    (hrank : (o.r:ℝ) ≤ initial*Fintype.card o.X) (hradius : o.x = gridY m)
    (hlen₀ : 1 ≤ len),
    ChosenOrbitAtField row col r f a k d₀ eF eD BF cW cM cA E b α₁ p place L x m Δ initial F := by
  obtain ⟨C₁,z,E,hcost,hT,run⟩ := chosenOrbitRetained (deg := fun i => (degrees i:ℝ))
    scale.m_top (tendsto_natCast_atTop_atTop.comp scale.D_top) scale.log_R scale.log_D
    hk hdim ha budget power hloss hlog (b+4+6) d₁ t I J r
  refine ⟨C₁,z,E,hcost,hT,?_⟩
  intro B
  obtain ⟨Cside,fit,reg⟩ := run B
  refine ⟨Cside,fit,?_⟩
  filter_upwards [reg] with i price
  intro m Δ eF eD BF cW cM cA α₁ Base _ _ p _ place _ _ _ L _ _ _ x initial F _ _ _ _ _ _ _ _
    event W₀ R prec o d hfield hdGrid letters n deg len hdeg den hlen degBound hl hletters hden
    M archM hM hdM hArch hbb₁ harch₁ hM₀ pair imag hi _ fw hdenCost hn₁ hl₁₀ Γ plane hwidth sz
    _ _ _ hp S hτ models hsu hrank hradius hlen₀
  refine .mk (den:=den) o d hfield hdGrid letters hdeg hlen degBound hl hletters hden
    M archM hM hdM hArch hbb₁ harch₁ hM₀ pair imag hi fw hdenCost hn₁ hl₁₀ plane hwidth sz
    power (heightLoss i) (budget+1) Cside C₁ z S hτ ?_ models hsu hrank hradius hlen₀
  exact price (Base:=L) row col a o.H o.N₀ o.x o.digits (receiveField F p place)
    (fun v => algebraMap F (receiveField F p place v))
    (fun v => (algebraMap ℚ_[p] (receiveField F p place v)) ∘ x) letters o.Z M _ hM hp pair

#print axioms chosenOrbitFieldAuto
end
end Q484.HeightGrid.Direct
