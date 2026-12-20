import Q484.HeightFull.OrbitBaseJetGrid
import Q484.HeightFull.LongTorsionPoint
import Q484.HeightFull.ShortIntegralModels
import Q484.Tensor.LocalPath

namespace Q484.HeightGrid
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Tensor MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
variable {F K V I A : Type} [Field F] [DecidableEq F] [NormedField K] [DecidableEq K]
    [CharZero K] [IsUltrametricDist K] [LinearOrder I] [AddCommGroup A]
    {N : ℕ} [NeZero N]

theorem entry75JinPureAbscissa (E : WeierstrassCurve F) (σ : F →+* K)
    (h₁ : ‖σ E.a₁‖ ≤ 1) (h₂ : ‖σ E.a₂‖ ≤ 1) (h₃ : ‖σ E.a₃‖ ≤ 1)
    (h₄ : ‖σ E.a₄‖ ≤ 1) (h₆ : ‖σ E.a₆‖ ≤ 1) (hn : ‖(N:K)‖ = 1)
    (β : killedBy N A ≃+ ZMod N × ZMod N) (f : A →+ E.toAffine.Point)
    (y w : Col I (PairIndex I) → ZMod N)
    (hpure : (columnSplit I N w).2 = (columnSplit I N y).2)
    (side : Bool) (j : Fin 2) (x : V → K) {δ : ℝ} (hd : 0 ≤ δ) :
    let a := fun u => affineCoords E.toAffine (f (orbitPurePoint β u side j)) false
    localPair 1 δ (σ (a y)) (eval x (MvPolynomial.map σ (C (a w)))) := by
  intro a
  have he : a w = a y := by simp only [a,orbitPurePoint,hpure]
  rw [he,map_C,eval_C]
  have ht : N • orbitPurePoint β y side j = 0 := by
    unfold orbitPurePoint
    exact (β.symm _).property
  have hu : ‖σ (a y)‖ ≤ 1 := by
    unfold a
    rw [← integralPointMap_coords]
    let P := integralPointMap E σ (f (orbitPurePoint β y side j))
    by_cases hz : P = 0
    · change ‖affineCoords (E.map σ).toAffine P false‖ ≤ 1
      rw [hz]
      change ‖(0:K)‖ ≤ 1
      simp
    exact torsion_long_integral (E.map σ).toAffine h₁ h₂ h₃ h₄ h₆ P hz N
      (by simp only [P,← map_nsmul,ht,map_zero]) hn
  exact ⟨hu,hu,by simpa using hd⟩

#print axioms entry75JinPureAbscissa
end Q484.HeightGrid
