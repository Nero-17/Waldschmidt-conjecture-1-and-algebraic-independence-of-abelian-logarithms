import Q484.HeightFull.ChosenSignedDistance
import Q484.HeightFull.ChosenSignedNear
open Q484.QuantTheta Q484.MovingCompare
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Main Q484.Stopping MvPolynomial Filter
open scoped Classical
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 3500000 in
theorem stage_distance_signed
    (r : ℕ) (fst snd : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) p ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z p)
    (D : ℕ) {T : Type} [Fintype T] (idx : T ≃ (Fin (2*r) → Col I J))
    (c : (Fin (2*r) → Col I J) → ℚ)
    (hc : Φ = continuousRationalFunctional ℂ c) :
    ∀ᶠ l : ℕ in atTop, ∀ (H : ℕ → ℤ) (ε : ℕ → ℝ) (j : ℕ),
      (∀ i < j, H i ≤ ((2^(l^4) : ℕ) : ℤ) ∧ ε i ≤ ((2:ℝ)^(2*l^5))⁻¹) →
      let W := markedStage r (markNormalized fst snd e n U v z 0 0) H ε j
      (∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix fst snd e n u c) x ∈ W) →
      ∀ k : ℕ, l ≤ k → k ≤ 2*l → ∀ L : ℕ, L ≤ k^D →
      W ⊓ LinearMap.ker Φ.toLinearMap < W ∧
      ∀ (F : Set ((Fin (2*r) → Col I J) → ℤ)), W = equationSpace ℂ F →
      ∀ i : MarkParam I J → Fin L, ∀ direction : T → ℂ,
        U.det^(2*r) • direction = gridTensor fst snd r U p a (some i) ∘ idx →
        Metric.infDist (WithLp.toLp 2 direction : EuclideanSpace ℂ T)
          (complexSpace (pull idx (equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c))) : Set _) ≤
          (2:ℝ)^(-((k:ℝ)^4)) := by
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (Real.sqrt (Fintype.card T : ℝ) * ‖(U.det^(2*r))⁻¹‖)
  filter_upwards [stage_near_signed r fst snd e n U v z hn hU p a Φ ha read D,
    eventually_ge_atTop (n₀+1)] with l near hl
  intro H ε j prev W stable k hlk hk L hL
  obtain ⟨hlt,y,hy,hy₀,dist⟩ := near H ε j prev stable k hlk hk L hL
  refine ⟨hlt,?_⟩
  intro F hF i direction heq
  have he : direction = ((U.det^(2*r))⁻¹ • gridTensor fst snd r U p a (some i)) ∘ idx := by
    change direction = (U.det^(2*r))⁻¹ • (gridTensor fst snd r U p a (some i) ∘ idx)
    rw [← heq,inv_smul_smul₀ (pow_ne_zero _ hU)]
  rw [he]
  refine permuteRationalDistance idx F c (by omega : 0 < k) _ ?_ ?_ ?_ (dist i)
  · exact hn₀.le.trans (by exact_mod_cast (show n₀ ≤ k by omega))
  · rw [← hF]
    exact hy i
  · rw [← hc]
    exact hy₀ i

#print axioms stage_distance_signed
end Q484.HeightGrid
