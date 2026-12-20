import Q484.HeightFull.RankStopStage
import Q484.HeightFull.RankStopScaledResidual
import Q484.HeightFull.RankStopLabelWord
import Q484.HeightFull.FrequencyStage
import Q484.HeightFull.LabelWord

namespace Q484.Signed
open Q484.Height Q484.Main Q484.Criterion Q484.Crystal Q484.Readout Q484.Stopping Q484.Upper Filter
open scoped Classical
variable {I : Type} [LinearOrder I] [Fintype I]
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

theorem rankStopFrequencyLabels (e n : ℤ) (hn : n ≠ 0) (r₀ : ℕ) (w : Col I (PairIndex I) → ℂ)
    (H : ℕ → ℕ → ℤ) (j levels bit : ℕ → ℕ)
    (hsmall : ∀ᶠ t in atTop, ∀ i < j t, H t i ≤ (2:ℤ)^(bit t))
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (hp : ∀ᶠ t in atTop, (pool t).Nonempty)
    (many : ∀ q : ℕ, ∀ᶠ t in atTop,
      2*(q + bit t * (Fintype.card (MarkWord I (PairIndex I) (2*r₀))+1)) ≤ (pool t).card)
    {K : Type} [Field K] [NumberField K]
    {L : ℕ → Type} [∀ t, Field (L t)] [∀ t, NumberField (L t)]
    [∀ t, Algebra K (L t)] [∀ t, IsScalarTower ℚ K (L t)]
    [∀ t, FiniteDimensional K (L t)] [∀ t, IsGalois K (L t)]
    [∀ t, Fintype (L t ≃ₐ[K] L t)]
    {N q : ℕ → ℕ} [∀ t, NeZero (N t)]
    (hq : ∀ t, q t ∣ N t) (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t)
    (base : MarkWord I (PairIndex I) (2*r₀))
    (σ : ∀ t, (L t ≃ₐ[K] L t) →* CoordinateAut (Col I (PairIndex I)) (N t))
    (y : ℕ → ℕ)
    (r u : ℕ → ℕ) (b x D : ℕ → ℝ) (c a : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hD : Tendsto D atTop atTop)
    (bounds : ∀ᶠ t in atTop, 0 < r t ∧ 0 < y t ∧ ∀ p ∈ pool t, y t ≤ p)
    (budget : ∀ᶠ t in atTop, 8 * (r t * u t) ≤ (pool t).card ∧
      (∀ p ∈ pool t, b t ≤ 1 / (p:ℝ)) ∧ 0 ≤ x t ∧ x t ≤ 1 ∧
      x t ≤ u t * b t ∧ c * D t ^ (-a / 2) ≤ (x t / 2) ^ (r t))
    (B : ∀ t, ∀ p : ↥(pool t), Submodule (ZMod p.val) (MarkWord I (PairIndex I) (2*r₀) → ZMod p.val))
      [∀ t, ∀ p : ↥(pool t), Fintype (B t p →ₗ[ZMod p.val] (reducedEquationLattice p.val (stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀)) (pureCoordinates (2*r₀) w) (H t) (stageError (Fintype.card (MarkWord I (PairIndex I) (2*r₀))) (levels t)) (j t))))]
      (h : ∀ t, ∀ p : ↥(pool t), IsCompl ((reducedEquationLattice p.val (stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀)) (pureCoordinates (2*r₀) w) (H t) (stageError (Fintype.card (MarkWord I (PairIndex I) (2*r₀))) (levels t)) (j t)))) (B t p))
      (image : ∀ᶠ t in atTop, ∀ p : ↥(pool t), (n : ZMod p.val) ≠ 0 ∧
        ∀ (u₀ : I → ZMod p.val × ZMod p.val) (c₀ : PairIndex I → ZMod p.val),
        ∃ g : L t ≃ₐ[K] L t, ∀ m Y,
          columnSplit I p.val (reduceRepresentation (hd t p) (σ t) g
            ((columnSplit I p.val).symm (m,Y))) =
            (mOneAct (e : ZMod p.val) (n : ZMod p.val) u₀ c₀ m,Y))
      (models : ∀ᶠ t in atTop, ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] (reducedEquationLattice p.val (stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀)) (pureCoordinates (2*r₀) w) (H t) (stageError (Fintype.card (MarkWord I (PairIndex I) (2*r₀))) (levels t)) (j t))),
        FrequencyCount base (pool t) (hq t) (hd t) (stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀)) (pureCoordinates (2*r₀) w) (H t) (stageError (Fintype.card (MarkWord I (PairIndex I) (2*r₀))) (levels t)) (j t)) (B t) (h t)
          (wordRepresentation (2*r₀) (σ t)) (r t) (y t) z (D t ^ (-a))) :
      RankStopStable (fun a : PairIndex I => a.val.1) (fun a => a.val.2) ((e:ℂ)/n) r₀ w H j levels := by
  refine rankStopStage (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
    e n hn r₀ w H (fun t => stageError (Fintype.card (MarkWord I (PairIndex I) (2*r₀))) (levels t))
    j bit pool hsmall hp many hq hd base (fun t => wordRepresentation (2*r₀) (σ t))
    y r u b x D c a hc ha hD bounds budget B h ?_ models
  filter_upwards [image] with t ht
  intro p
  refine ⟨(ht p).1,?_⟩
  intro v z
  obtain ⟨g,hg⟩ := rankStopLabelWord (hd t p) (σ t) (e : ZMod p.val) (n : ZMod p.val)
    (ht p).1 (ht p).2 v z
  exact ⟨g,hg (2*r₀)⟩

#print axioms rankStopFrequencyLabels
end Q484.Signed

