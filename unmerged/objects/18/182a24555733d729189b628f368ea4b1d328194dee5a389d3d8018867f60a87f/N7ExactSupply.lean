import Q484.HeightFull.RankStopStageData
import Q484.HeightFull.N7JointAvoidance
import Q484.HeightFull.ChosenStageModelsScaled
import Q484.HeightFull.RankStopTwistZero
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
theorem n7ExactSupply {I J : Type} [Nonempty (MarkParam I J)] [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (ε₀ : ℂ) (e : Fin d ≃ Col I J) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (depth : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) (hr : 0 < r)
    (v : I → ℂ × ℂ) (z : J → ℂ)
    (c : (Fin (2*r) → Col I J) → ℚ)
    (ha : aeval (fun j => (a j : ℂ)) f ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (markedSample r U z) = U.det ^ r * aeval z f)
    {b : ℕ} (hb : 0 < b)
    (j : ℕ → ℕ) (prime : ℕ) (hp : prime.Prime) :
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
    w .scalar ≠ 0 →
    ∃ seq q : ℕ → ℕ, PaperScale seq (fun t => Q484.Scales.degree b t (j t)) ∧
    (∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
      ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
        (forms t) (pool t) prime (2*r) (lvl t) (q t)) ∧
    ∃ (nz : ∀ t, NeZero (seq t ^ (2*r))) (hq : ∀ t, q t ∣ seq t ^ (2*r))
      (hd : ∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)),
    letI := nz
    letI : ∀ t, ∀ l : ↥(pool t), Fact l.val.Prime := fun t l => ⟨(Finset.mem_filter.mp l.property).2⟩
    ∃ (power : ℕ) (B : ∀ t, ∀ l : ↥(pool t), Submodule (ZMod l.val) (MarkWord I J (2*r) → ZMod l.val)),
      (∀ t, ∀ l : ↥(pool t), IsCompl (reducedEquationLattice l.val (forms t)) (B t l)) ∧
      ∀ᶠ t in atTop,
        let idx := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) e
        let S := samplingSubgroup (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pool t) (hq t) (hd t) (B t)
        chosenStageModelData e row col r f a depth Ω U hτ hU power (seq t)
          (S.map (permute idx (seq t ^ (2*r))).toAddMonoidHom)
          (Q484.Scales.degree b t (j t) : ℝ) ((2:ℝ)^Q484.Scales.count b t (j t)) := by
  intro n w lvl forms pool growth prev stable stop hw
  obtain ⟨_,_,_,_,seq,q,scale,nz,hq,hd,selected⟩ :=
    n7JointAvoidance r n rfl w hw hb stop prime (2*r) hp (by omega)
  have sample : ∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
      ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
        (forms t) (pool t) prime (2*r) (lvl t) (q t) :=
    selected.mono fun _ hs => ⟨hs.1,hs.2.1⟩
  refine ⟨seq,q,scale,sample,nz,hq,hd,?_⟩
  exact rankStopStageData ε₀ e row col r f a depth Ω U hτ hU hr v z c ha read hb
    j seq q prime growth prev stable stop sample nz hq hd

#print axioms n7ExactSupply
end Q484.CompareFull.Split
