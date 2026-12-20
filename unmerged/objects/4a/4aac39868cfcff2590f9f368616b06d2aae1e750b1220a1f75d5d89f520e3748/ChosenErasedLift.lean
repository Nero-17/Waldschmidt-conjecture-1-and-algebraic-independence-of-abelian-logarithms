import Q484.HeightFull.ChosenEraseRows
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

theorem chosen_erased_lift (p : ℕ) [Fact p.Prime] (K : W → Type)
    [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)]
    [∀ v, NormedAlgebra ℚ_[p] (K v)]
    (σ : ∀ v, F →+* K v) (x : ∀ v, MarkParam I J → K v)
    (prime : W → HeightOneSpectrum (𝓞 F))
    (compat : ∀ v a, ‖σ v a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (dense : ∀ v, DenseRange (σ v)) (fw : complexBallApproximation F)
    (op : W → Ξ → Matrix X X (MvPolynomial V F))
    (A : Ξ → Matrix X X F) (R : Matrix X X F) (corr : W → Matrix X X F)
    (bad : W → Ξ → Finset X) (deleted : ℕ)
    (H P : ℝ) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hu : ∀ v z, (bad v z).card ≤ deleted)
    (B C₀ : ℝ) (hb : (2:ℝ)^(-40*P) ≤ B) (hc : 0 ≤ C₀) (hbc : B*C₀ ≤ (2:ℝ)^H)
    (ht : ∀ v i j, ‖σ v (corr v i j)‖ ≤ C₀)
    (hr : ∀ v z i, i ∉ bad v z → ∀ j, ‖σ v (A z i j)‖ ≤ B)
    (he : ∀ v z i, i ∉ bad v z → ∀ j, ‖σ v (A z i j) - eval (x v)
      (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (op v z i j)))‖ ≤ (2:ℝ)^(-40*P))
    (hL : ∀ v z i j, ‖σ v ((A z * R) i j)‖ ≤ (2:ℝ)^H) :
    let op := fun v z => eraseRows (bad v z) (op v z)
    let Dstar := fun v z => eraseRows (bad v z) ((A z).map (σ v))
    let D := fun v z => (op v z).map (fun f => eval (x v)
      (MvPolynomial.map (σ v) (chartSubstitution row col scale idx f)))
    let E := fun v z => (A z * R).map (σ v) - Dstar v z + D v z * (1 - (corr v).map (σ v))
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log p / Real.log 2)⌉₊ + 1
    ∃ lift : W → Ξ → Matrix X X F,
      (∀ v z i j, ∃ t : 𝓞 F, ((p^(2*e):ℕ):F) * lift v z i j = algebraMap (𝓞 F) F t) ∧
      (∀ v z i j (τ : F →+* ℂ), ‖τ (lift v z i j)‖ ≤ (Fintype.card X : ℝ) *
          (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e)^2) ∧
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
  intro masked star D E e m
  have data := fun v z => erase_rows_bounds (σ v) (A z) (op v z)
    ((eval (chartArgument row col scale (x v) ∘ idx)).comp (MvPolynomial.map (σ v)))
    (corr v) (bad v z) (by positivity) hb hc (ht v) (hr v z) (by simpa only [chartSubstitution_eval,RingHom.comp_apply] using he v z)
  refine actual_tail_lift_arch row col scale idx p K σ x prime compat dense fw masked A R corr star
    deleted H P hH hP (fun v z => (data v z).1.trans (hu v z)) hL
    ?_ ?_
  · intro v z i j
    simpa only [masked,star,Matrix.map_apply,chartSubstitution_eval,RingHom.comp_apply] using (data v z).2.1 i j
  · intro v z i j
    simpa only [masked,Matrix.mul_apply,Matrix.map_apply,chartSubstitution_eval,RingHom.comp_apply] using ((data v z).2.2 i j).trans hbc
#print axioms chosen_erased_lift
end Q484.HeightGrid
