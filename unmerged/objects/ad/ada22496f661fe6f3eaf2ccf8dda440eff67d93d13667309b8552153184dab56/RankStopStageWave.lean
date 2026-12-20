import Q484.HeightFull.RankStopStageData
import Q484.HeightFull.ChosenStageWave
import Q484.HeightFull.RankStopLoss
import Q484.HeightFull.RankStopSmoothPrice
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
def rankStopWaveRun {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (b : ℕ) (j seq : ℕ → ℕ) (d power : ℕ) (budget C₁ E Cside : ℝ) : Prop :=
    ∀ cA : ℝ, ∀ᶠ i in atTop,
    let m := seq i
    let Δ := Q484.Scales.degree b i (j i)
    let cube := m^3
    let len := (2*r)*((2*r)*(3*2^(2*r)))
    let archM := ((m:ℝ)*(Δ:ℝ)^(2*exponent d (2*r)))*(smoothR m)^cA
    ∀ (eF C : ℕ) (BF cM α₁ : ℝ),
    let W₀ := (m:ℝ)*(smoothR m)^((C+130:ℕ):ℝ)
    ∀
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    {F : Type} [Field F] [NumberField F] [Algebra Base F]
    [Algebra L F] [FiniteDimensional L F] [IsScalarTower ℚ L F] [IsGalois L F]
    [Fintype (F ≃ₐ[L] F)] {Ξ Y : Type} [Fintype Y] [DecidableEq Y]
    {prec : ℝ} (Z : Ξ → Matrix Y Y F)
    (τ : F →ₐ[ℚ] ℂ) {H length : ℕ}
    (wave : ∃ o : DirectOrbitWave L (auxU (2*r) m) m eF W₀ (smoothR m) prec Z,
      o.τ = τ ∧ o.x = gridY m ∧ o.n = length ∧ o.l = gridS (2*r) m ∧ o.H = H ∧ o.N₀ = m^(2*r) ∧
      (o.r:ℝ) ≤ 2*(gridZ m)⁻¹ * Fintype.card Y ∧ (∀ t z, (o.digits t z).length ≤ len) ∧
      1 ≤ len ∧ len ≤ auxU (2*r) m ∧ W₀*smoothR m ≤ (m:ℝ)*(smoothR m)^((C+131:ℕ):ℝ))
    (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)

    (incl : ∀ v : ↥(primesOverFinset place (𝓞 F)), E₀ →+* receiveField F p place v)
    (letters : ↥(primesOverFinset place (𝓞 F)) → Ξ → Matrix Y Y (MvPolynomial (MarkParam I J) F))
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
    (hn₁ : length ≤ d^(2*r)*⌈(X m)^3⌉₊^(2*r))
    {Γ : Type} (plane : PlanarInput Γ)
    (size : ((length*gridS (2*r) m : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData H length (m^(2*r)) (gridS (2*r) m))) ≤ ((auxU (2*r) m):ℝ)/2)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin ((auxU (2*r) m)^100*cube+1)) × (F →ₐ[L] ℂ))]

    [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^(2*r))]
    (S : AddSubgroup ((Fin (2*r) → Fin d) → ZMod (m^(2*r))))
    (hτ : ∀ a : L, τ (algebraMap L F a) = algebraMap L ℂ a)
    (models : ∀ (v : ↥(primesOverFinset place (𝓞 F))) (g : F ≃ₐ[L] F)
      {grid : ℕ}, 1 ≤ grid → grid ≤ m^5 → ∀ node : MarkParam I J → Fin grid,
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ) (direction : (Fin (2*r) → Fin d) → ℂ),
        Four (relabelGroup g₀ S) (Δ:ℝ) ((2:ℝ)^Q484.Scales.count b i (j i)) m direction ∧
        Q484.CompareFull.Split.LocalizedLetters (Δ:ℝ) E (some (budget+4+6)) power ((2:ℝ)^30*(2*d+2:ℕ)+1) Cside C₁ S g₀ direction
          (orbitEmbedding τ g).toRingHom Y
          (fun q => (letters v q).map (eval (fun a => gridNode F (node a)))) H length (m^(2*r)) (gridS (2*r) m)),
    ChosenOrbitDataAt row col r f a (2*r) d eF 3 BF ((C+131:ℕ):ℝ) cM cA E budget α₁ p place L x m Δ (2*(gridZ m)⁻¹)
theorem rankStopWavePrices {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {b : ℕ} (hb : 0 < b) (j seq : ℕ → ℕ) (power : ℕ)
    (scale : PaperScale seq (fun t => Q484.Scales.degree b t (j t)))
    (hr : 0 < r) (hdim : 0 < d) (hexponent : 0 < exponent d (2*r)) (budget Emin : ℝ) (u₀ : ℕ) :
    ∃ (C₁ z E : ℝ) (v₀ : ℕ) (Cside : ℝ), Emin ≤ E ∧ 154 ≤ v₀ ∧
      ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside ∧ ((u₀+50:ℕ):ℝ) ≤ C₁ ∧
      max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ) ∧ C₁ ≤ z ∧ 6*z+1 ≤ E ∧
    (∀ᶠ t in atTop, (seq t : ℝ) * (Q484.Scales.degree b t (j t) : ℝ) ^ (2 * exponent d (2*r)) *
      smoothR (seq t) ^ ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ (seq t : ℝ) ^ 2) ∧
    rankStopWaveRun row col r f a b j seq d power budget C₁ E Cside := by
  obtain ⟨hloss,hlog⟩ := rankStopLoss hb j
  have wave :=
    chosenStageWave row col r f a scale (k:=2*r) (by omega) hdim hexponent
      ((2:ℝ)^30*(2*d+2:ℕ)) power hloss hlog budget Emin u₀
  obtain ⟨C₁,z₁,E,v₀,Cside,hEmin,hv,hside,hC,htarget,hCz,hE,run⟩ := wave
  refine ⟨C₁,z₁,E,v₀,Cside,hEmin,hv,hside,hC,htarget,hCz,hE,
    rankStopSmoothPrice scale hr hdim _,?_⟩
  exact run
#print axioms rankStopWavePrices
theorem rankStopStageWave {I J : Type} [Nonempty (MarkParam I J)] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (ε₀ : ℂ) (e : Fin d ≃ Col I J) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) (hr : 0 < r)
    (v : I → ℂ × ℂ) (z : J → ℂ)
    (c : (Fin (2*r) → Col I J) → ℚ)
    (ha : aeval (fun j => (a j : ℂ)) f ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (markedSample r U z) = U.det ^ r * aeval z f)
    {b : ℕ} (hb : 0 < b)
    (j seq q : ℕ → ℕ) (prime : ℕ)
    (scale : PaperScale seq (fun t => Q484.Scales.degree b t (j t)))
    (hdim : 0 < d) (hexponent : 0 < exponent d (2*r)) (budget Emin : ℝ) (u₀ : ℕ) :
    let n := Fintype.card (MarkWord I J (2*r))
    let w := markNormalized row col 1 1 U v z 0 0
    let lvl := fun t => stageSize n (level b n t) (j t)
    let forms := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
      (cutoff b t) (stageError n (level b n t)) (j t)
    let pool := scaledPool b j
    Tendsto lvl atTop atTop →
    (∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ ((2^((lvl t)^4) : ℕ) : ℤ) ∧
      stageError n (level b n t) i ≤ ((2:ℝ)^(2*(lvl t)^5))⁻¹) →
    RankStopStable row col ε₀ r w (cutoff b) j (level b n) →
    (∀ᶠ t in atTop, markStopped r n w (cutoff b t) (level b n t) (j t)) →
    (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
      ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
        (forms t) (pool t) prime (2*r) (lvl t) (q t)) →

    ∀ (nz : ∀ t, NeZero (seq t ^ (2*r))) (hq : ∀ t, q t ∣ seq t ^ (2*r))
      (hd : ∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)),
    letI := nz
    letI : ∀ t, ∀ l : ↥(pool t), Fact l.val.Prime := fun t l => ⟨(Finset.mem_filter.mp l.property).2⟩
    ∃ (power : ℕ) (B : ∀ t, ∀ l : ↥(pool t), Submodule (ZMod l.val) (MarkWord I J (2*r) → ZMod l.val)),
      (∀ t, ∀ l : ↥(pool t), IsCompl (reducedEquationLattice l.val (forms t)) (B t l)) ∧
      (∀ᶠ t in atTop,
        let idx := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) e
        let S := samplingSubgroup (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pool t) (hq t) (hd t) (B t)
        chosenStageModelData e row col r f a 5 Ω U hτ hU power (seq t)
          (S.map (permute idx (seq t ^ (2*r))).toAddMonoidHom)
          (Q484.Scales.degree b t (j t) : ℝ) ((2:ℝ)^Q484.Scales.count b t (j t))) ∧
    ∃ (C₁ z E : ℝ) (v₀ : ℕ) (Cside : ℝ), Emin ≤ E ∧ 154 ≤ v₀ ∧
      ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside ∧ ((u₀+50:ℕ):ℝ) ≤ C₁ ∧
      max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ) ∧ C₁ ≤ z ∧ 6*z+1 ≤ E ∧
    (∀ᶠ t in atTop, (seq t : ℝ) * (Q484.Scales.degree b t (j t) : ℝ) ^ (2 * exponent d (2*r)) *
      smoothR (seq t) ^ ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ (seq t : ℝ) ^ 2) ∧
    rankStopWaveRun row col r f a b j seq d power budget C₁ E Cside := by
  intro n w lvl forms pool growth prev stable stop sample nz hq hd
  letI : ∀ t, NeZero (seq t ^ (2*r)) := nz
  letI : ∀ t, ∀ l : ↥(pool t), Fact l.val.Prime := fun t l => ⟨(Finset.mem_filter.mp l.property).2⟩
  choose B h using fun t (l : ↥(pool t)) => (reducedEquationLattice l.val (forms t)).exists_isCompl
  have models := chosenStageModelsScaled ε₀ e row col r f a 5 Ω U hτ hU hr v z
    (continuousRationalFunctional ℂ c) ha read hb c rfl j seq q prime
  dsimp only at models
  rw [rankStopNormalizedZero row col ε₀ U v z] at models
  refine ⟨(chosenGeneratorModels e row col r f a 5 Ω U hτ hU).choose,B,h,?_,rankStopWavePrices row col r f a hb j seq _ scale hr hdim hexponent budget Emin u₀⟩
  filter_upwards [models growth prev stable stop sample] with t ht
  exact ht (hq t) (hd t) (B t) (h t)
#print axioms rankStopStageWave
end Q484.CompareFull.Split






