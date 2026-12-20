import Q484.HeightFull.GridTargetModel
import Q484.HeightFull.GridTargetPoint
import Q484.HeightFull.GridModelMatch
namespace Q484.Height
open Q484.Crystal Q484.HeightDisk SigmaPeriods WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
variable {D K L : Type} [Field D] [Field K] [CharZero K] [DecidableEq K] [Algebra D K]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (C₀ : WeierstrassCurve.Affine D) [(C₀.baseChange K).IsElliptic]
    (M : WeierstrassCurve K) [M.IsElliptic] (g : K →+* L)
    (h1 : (C₀.baseChange K).a₁ = 0) (h2 : (C₀.baseChange K).a₂ = 0)
    (h3 : (C₀.baseChange K).a₃ = 0) (h4 : (C₀.baseChange K).a₄ = -M.c₄/48)
    (h6 : (C₀.baseChange K).a₆ = -M.c₆/864)

include h1 h2 h3 h4 h6
theorem gridTargetOutside (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (a1 : ‖g M.a₁‖ ≤ 1) (a2 : ‖g M.a₂‖ ≤ 1)
    (Q : Point (C₀.baseChange K)) (hn : Q ≠ 0)
    (hx : ‖g (gridAffineX C₀ Q)‖ < (p:ℝ)^12) :
    let P := jetPointMap M g ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm Q)
    ∃ (x y : L) (h : (M.map g).toAffine.Nonsingular x y), P = .some x y h ∧ ‖x‖ < (p:ℝ)^12 := by
  intro P
  have hl : ‖affineCoords (M.map g).toAffine P false‖ < (p:ℝ)^12 :=
    lt_of_not_ge (fun he => hx.not_ge ((gridTargetThreshold C₀ M g h1 h2 h3 h4 h6 p a1 a2 Q).mpr he))
  have np : P ≠ 0 := by
    intro he
    have eq := jetPointMap_inj M g (he.trans (map_zero (jetPointMap M g)).symm)
    exact hn ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm.injective
      (eq.trans (map_zero _).symm))
  generalize P = R at hl np ⊢
  cases R with
  | zero => exact (np rfl).elim
  | some x y h => exact ⟨x,y,h,rfl,hl⟩

theorem gridVectorOutside {I : Type} (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (a1 : ‖g M.a₁‖ ≤ 1) (a2 : ‖g M.a₂‖ ≤ 1)
    (Q : I → Point (C₀.baseChange K)) (Y : I → (M.map g).toAffine.Point)
    (matchY : ∀ i, Y i = jetPointMap M g
      ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm (Q i)))
    (hn : ∀ i, Q i ≠ 0) (hx : ∀ i, ‖g (gridAffineX C₀ (Q i))‖ < (p:ℝ)^12) :
    ∀ i, ∃ (x y : L) (h : (M.map g).toAffine.Nonsingular x y),
      Y i = .some x y h ∧ ‖x‖ < (p:ℝ)^12 := by
  intro i
  rw [matchY]
  exact gridTargetOutside C₀ M g h1 h2 h3 h4 h6 p a1 a2 (Q i) (hn i) (hx i)
#print axioms gridTargetOutside
#print axioms gridVectorOutside
end Q484.Height

