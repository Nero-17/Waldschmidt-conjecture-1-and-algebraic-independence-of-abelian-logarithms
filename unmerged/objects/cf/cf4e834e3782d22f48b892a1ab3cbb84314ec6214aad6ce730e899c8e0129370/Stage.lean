import Q484.HeightFull.ChosenSignedFourActualScaled
import Q484.HeightFull.ChosenStageModels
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
theorem chosenStageModelsScaled {I J : Type} [Nonempty (MarkParam I J)] [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (ε₀ : ℂ) (e : Fin d ≃ Col I J) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (depth : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) (hr : 0 < r)
    (v : I → ℂ × ℂ) (z : J → ℂ)
    (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) f ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z f)
    {b : ℕ} (hb : 0 < b)
    (c : (Fin (2*r) → Col I J) → ℚ)
    (hc : Φ = continuousRationalFunctional ℂ c)
    (j seq q : ℕ → ℕ) (prime : ℕ) :
    let n := Fintype.card (MarkWord I J (2*r))
    let w := markNormalized row col ε₀ 1 U v z 0 0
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
    let power := (chosenGeneratorModels e row col r f a depth Ω U hτ hU).choose
    ∀ᶠ t in atTop,
      let N := seq t ^ (2*r)
      let idx := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) e
      letI : ∀ l : ↥(pool t), Fact l.val.Prime := fun l => ⟨(Finset.mem_filter.mp l.property).2⟩
      ∀ [NeZero (seq t ^ (2*r))] (hq : q t ∣ N) (hd : ∀ l : ↥(pool t), l.val ∣ N)
        (B : ∀ l : ↥(pool t), Submodule (ZMod l.val) (MarkWord I J (2*r) → ZMod l.val)),
        (∀ l : ↥(pool t), IsCompl (reducedEquationLattice l.val (forms t)) (B l)) →
        let S := samplingSubgroup (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pool t) hq hd B
        let S' := S.map (permute idx N).toAddMonoidHom
        let S := S'
        let D := (Q484.Scales.degree b t (j t) : ℝ)
        let heightLoss := ((2:ℝ)^Q484.Scales.count b t (j t))
        let m := seq t
        chosenStageModelData e row col r f a depth Ω U hτ hU power m S D heightLoss := by
  intro rank w lvl forms pool growth prev stable stop sample
  have hgen := chosenGeneratorModels e row col r f a depth Ω U hτ hU
  have htop : Tendsto seq atTop atTop := tendsto_atTop_mono' atTop (sample.mono (fun t h =>
    show lvl t ≤ seq t from h.1.symm ▸ h.2.2.2.2.1)) growth
  intro power
  filter_upwards [htop.eventually hgen.choose_spec,stage_four_signed_actual_scaled ω ε₀ r hr row col U v z hτ f a Φ ha read depth hb e c hc j seq q prime growth prev stable stop sample] with t hm hf
  intro N idx nz hq hd B hcompl S₀ S' S D heightLoss m
  obtain ⟨hindex, hall⟩ := hf hq hd B hcompl
  unfold chosenStageModelData
  intro _ F _ _ E target K Cside C σ n g₂ hn L hl₀ hl₁ x act σ₀ ζ χ hζ hroot hχ hval
    B₀ Terms K₀ curve hg point terms pol index small cut permG T lift bad c₀ s₀ deleted hbad ht hlift hd₁ hc₁ index₁ ℓ hℓ hl hs hn' hsize
    polys perm op repl R P P₁ full Jsize H labelsS node coeff M h₀ hside chart velocity region η ρ δ upper C₁ mass D₁ H₁ bits
    hB hz hmass₁ hη hρ hδ hu hl' hc' hcut cost hd' hC hdir hmass omitted excluded hc₀ ht' hε hW htube hgrid bound

  exact hm (D:=D) (E:=E) (heightLoss:=heightLoss) (target:=target) (K:=K) (Cside:=Cside) (C:=C)
    σ n g₂ hn hl₀ hl₁ x act σ₀ ζ χ hζ hroot hχ hval curve hg point terms pol index small cut permG T lift bad
    hbad ht hlift hd₁ hc₁ (Nat.mul_pos (by decide) hr) S hindex index₁ ℓ hℓ hl hs hn' hsize hside
    region η ρ δ upper C₁ mass D₁ H₁ bits hB hz hmass₁ hη hρ hδ hu hl' hc' hcut cost hd' hC hdir hmass
    omitted excluded hc₀ ht' hε hW htube hgrid bound (hall L hl₁ σ Ω hU x (σ n) hn)
#print axioms chosenStageModelsScaled
end Q484.CompareFull.Split

