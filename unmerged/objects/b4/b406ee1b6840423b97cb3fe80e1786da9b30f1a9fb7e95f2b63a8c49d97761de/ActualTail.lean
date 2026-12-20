import Q484.SignedFull.ActualRightLift
import Q484.MixedFull.GridSectionTail
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
open Q484.Smooth Q484.Spectral Q484.MovingCompare Q484.Local Q484.Mixed IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {I J V X F Ξ W : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))

omit [NumberField F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)] in
theorem actual_tail_entry {L : Type} [NontriviallyNormedField L] [CompleteSpace L]
    [IsUltrametricDist L] (σ : F →+* L) (x : MarkParam I J → L)
    (layers : ℕ → MvPolynomial V F) (value : L) (H P : ℝ)
    (hp : 0 ≤ P) (hc : H ≤ (2 : ℝ)^P)
    (hd : ∀ n, (layers n).totalDegree ≤ n)
    (hs : HasSum (fun n => eval (chartArgument row col scale x ∘ idx)
      (MvPolynomial.map σ (layers n))) value)
    (hb : ∀ n, ‖eval (chartArgument row col scale x ∘ idx)
      (MvPolynomial.map σ (layers n))‖ ≤ H * (1/2 : ℝ)^n) :
    let cut := ⌈41 * P⌉₊
    let f := ∑ n ∈ Finset.range (cut + 1), layers n
    (chartSubstitution row col scale idx f).totalDegree ≤ cut * 2 ∧
      ‖value - eval x (MvPolynomial.map σ (chartSubstitution row col scale idx f))‖ ≤
        (2:ℝ)^(-40*P) := by
  intro cut f
  obtain ⟨deg,tail⟩ := grid_section_tail σ (chartArgument row col scale x ∘ idx)
    layers hd hs hb hc hp
  rw [chartSubstitution_eval]
  exact ⟨(chartSubstitution_degree row col scale idx f).trans
    (Nat.mul_le_mul_right 2 deg),tail⟩

#print axioms actual_tail_entry

theorem actual_tail_right_lift (p : ℕ) [Fact p.Prime] (K : W → Type)
    [∀ v, NontriviallyNormedField (K v)] [∀ v, CompleteSpace (K v)] [∀ v, IsUltrametricDist (K v)]
    [∀ v, NormedAlgebra ℚ_[p] (K v)]
    (σ : ∀ v, F →+* K v) (x : ∀ v, MarkParam I J → K v)
    (prime : W → HeightOneSpectrum (𝓞 F))
    (compat : ∀ v a, ‖σ v a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (dense : ∀ v, DenseRange (σ v)) (fw : complexBallApproximation F)
    (layers : W → Ξ → X → X → ℕ → MvPolynomial V F)
    (A : Ξ → Matrix X X F) (R : Matrix X X F) (corr : W → Matrix X X F)
    (Dstar : ∀ v, Ξ → Matrix X X (K v)) (deleted : ℕ)
    (H P : ℝ) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hu : ∀ v z, ((A z).map (σ v) - Dstar v z).rank ≤ deleted)
    (hL : ∀ v z i j, ‖σ v ((A z * R) i j)‖ ≤ (2:ℝ)^H) :
    let cut := ⌈41 * P⌉₊
    let op := fun v z => Matrix.of fun i j =>
      ∑ n ∈ Finset.range (cut + 1), layers v z i j n
    let D := fun v z => (op v z).map (fun f => eval (x v)
      (MvPolynomial.map (σ v) (chartSubstitution row col scale idx f)))
    let E := fun v z => (A z * R).map (σ v) - Dstar v z + D v z * (1 - (corr v).map (σ v))
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log p / Real.log 2)⌉₊ + 1
    ∀ (B : W → Ξ → X → X → ℝ), (∀ v z i j, B v z i j ≤ (2:ℝ)^P) →
    (∀ v z i j n, (layers v z i j n).totalDegree ≤ n) →
    (∀ v z i j, HasSum (fun n => eval (chartArgument row col scale (x v) ∘ idx)
      (MvPolynomial.map (σ v) (layers v z i j n))) (Dstar v z i j)) →
    (∀ v z i j n, ‖eval (chartArgument row col scale (x v) ∘ idx)
      (MvPolynomial.map (σ v) (layers v z i j n))‖ ≤ B v z i j * (1/2 : ℝ)^n) →
    (∀ v z i j, ‖(D v z * (corr v).map (σ v)) i j‖ ≤ (2:ℝ)^H) →
    ∃ lift : W → Ξ → Matrix X X F,
      jointEnvelope (K := F) (fun t => ∃ v z i j, lift v z i j = t)
        (2 * (e:ℝ) * Real.log p + Real.log (max 1 ((Fintype.card X : ℝ) *
          (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e)^2))) ∧
      (∀ v z, (lift v z).rank ≤ (E v z).rank ∧
        (E v z).rank ≤ deleted + (1 - R).rank + (1 - corr v).rank) ∧
      (∀ v z i j, ‖E v z i j - σ v (lift v z i j)‖ ≤ (2:ℝ)^(-40*P)) ∧
      ∀ v z i j,
        let raw := op v z * (corr v).map (C : F →+* MvPolynomial V F) + (lift v z).map C
        localPair ((2:ℝ)^H) ((2:ℝ)^(-40*P)) (σ v ((A z * R) i j))
          (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (raw i j)))) := by
  intro cut op D E e m B hB hd hs hb hc
  refine actual_right_lift row col scale idx p K σ x prime compat dense fw op A R corr
    Dstar deleted H P hH hP hu hL ?_ hc
  intro v z i j
  exact (actual_tail_entry row col scale idx (σ v) (x v) (layers v z i j)
    (Dstar v z i j) (B v z i j) P hP (hB v z i j) (hd v z i j)
    (hs v z i j) (hb v z i j)).2

#print axioms actual_tail_right_lift
end Q484.HeightGrid

