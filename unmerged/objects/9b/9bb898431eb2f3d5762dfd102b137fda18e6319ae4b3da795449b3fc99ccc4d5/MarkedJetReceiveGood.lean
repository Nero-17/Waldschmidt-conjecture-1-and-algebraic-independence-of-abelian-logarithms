import Q484.HeightFull.JetProjectiveCosts
namespace Q484.HeightFull
open NumberField IsDedekindDomain Q484.Division Q484.Local Q484.Mixed Q484.PositiveSection MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 1800000

theorem markedJetReceiveGood {T P F U Y K : Type} [Fintype T] [Fintype P] [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] {n : ℕ}
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (denom : T → P) (point : Y → T → P → F)
    (W₀ : Fin n → T × P → MvPolynomial (T × P) K) (q₀ : U → MvPolynomial (T × P) K)
    (J d e : ℕ) (H G B recvHeight : ℝ) :
    let W := fun i j => MvPolynomial.map (algebraMap K F) (W₀ i j)
    let q := fun u => MvPolynomial.map (algebraMap K F) (q₀ u)
    let x := fun y (j : T × P) => point y j.1 j.2 / point y j.1 (denom j.1)
    ∀ (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
      (hH : 0 ≤ H) (hG : 0 ≤ G) (hB : 0 ≤ B)
      (hc : (H + d*B + J*(G + e*B + Real.log p)) / Real.log 2 ≤ recvHeight)
      {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L]
      (σ : ↥(primesOverFinset place (𝓞 F)) → (F →+* L))
      (hs : ∀ v z, ‖σ v z‖ = ‖algebraMap F (receiveField F p place v) z‖)
      (hrq : ∀ v u m, ‖σ v ((q u).coeff m)‖ ≤ Real.exp H)
      (hrw : ∀ v i j m, ‖σ v ((W i j).coeff m)‖ ≤ Real.exp G)
      (except : ↥(primesOverFinset place (𝓞 F)) → U → Finset Y)
      (hrx : ∀ v u y, y ∉ except v u → ∀ i, ‖σ v (x y i)‖ ≤ Real.exp B),
      ∀ v u y, y ∉ except v u → ∀ k, (∑ i, k i) ≤ J →
        ‖algebraMap F (receiveField F p place v) (jetAtPoint denom W₀ q₀ (point y) u k)‖ ≤ (2:ℝ)^recvHeight := by
  intro W q x hd he hH hG hB hc L _ _ _ σ hs hrq hrw except hrx v u y hy k hk
  rw [← hs]
  rcases jetAtPoint_eval denom W₀ q₀ (point y) u k with h|h
  · rw [h,map_zero,norm_zero]; positivity
  rw [← h]
  refine (jetReceiveValue p (σ v) W q (x y) J d e H G B hH hG hB hd he
    (hrq v) (hrw v) (hrx v u y hy) u k hk).trans ?_
  rw [expToBits]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
#print axioms markedJetReceiveGood
end Q484.HeightFull
