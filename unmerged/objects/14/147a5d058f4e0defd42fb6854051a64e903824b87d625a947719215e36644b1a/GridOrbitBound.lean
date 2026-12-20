import Q484.HeightFull.GridTargetModel
import Q484.HeightFull.HpOrbitBall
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
theorem gridOutsideNorm (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (a1 : ‖g M.a₁‖ ≤ 1) (a2 : ‖g M.a₂‖ ≤ 1)
    (H : AddSubgroup (M.map g).toAffine.Point)
    (mem : ∀ P : (M.map g).toAffine.Point, P ∈ H ↔ P = 0 ∨
      ∃ (x y : L) (h : (M.map g).toAffine.Nonsingular x y), P = .some x y h ∧ (p:ℝ)^12 ≤ ‖x‖)
    (Q : Point (C₀.baseChange K))
    (ho : jetPointMap M g ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm Q) ∉ H) :
    ‖g (gridAffineX C₀ Q)‖ < (p:ℝ)^12 := by
  apply lt_of_not_ge
  intro hx
  have big := (gridTargetThreshold C₀ M g h1 h2 h3 h4 h6 p a1 a2 Q).mp hx
  apply ho
  rw [mem]
  generalize jetPointMap M g ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm Q) = P at big ⊢
  cases P with
  | zero => exact .inl rfl
  | some x y h => exact .inr ⟨x,y,h,rfl,big⟩

open MarkedProjection
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
    {J : I → Type} [∀ i, Fintype (J i)]

theorem gridOrbitBound (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (a1 : ‖g M.a₁‖ ≤ 1) (a2 : ‖g M.a₂‖ ≤ 1)
    (H : AddSubgroup (M.map g).toAffine.Point)
    (mem : ∀ P : (M.map g).toAffine.Point, P ∈ H ↔ P = 0 ∨
      ∃ (x y : L) (h : (M.map g).toAffine.Nonsingular x y), P = .some x y h ∧ (p:ℝ)^12 ≤ ‖x‖)
    (e : Fin d ≃ Col I (PairIndex I)) (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N U ≃+ ZMod N × ZMod N) (base : E →+ (I → B)) (t : U →+ B)
    (pts : ∀ i, J i → B) (aff : B →+ Point (C₀.baseChange K)) (y : Fin d → ZMod N)
    (hy : y ∉ hpOrbitBallBad e Q basis β base t pts
      (H.comap ((jetPointMap M g).comp
        ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm.toAddMonoidHom.comp aff)))) :
    let a := hpOrbitInput Q basis β e (Multiplicative.ofAdd y)
    let P := combined (base a.2.1) (fun s i => t (a.2.2 s i))
    ∀ i, ‖g (gridAffineX C₀ (aff (P i)))‖ < (p:ℝ)^12 ∧
      ∀ j, ‖g (gridAffineX C₀ (aff (P i) + aff (marks pts i j)))‖ < (p:ℝ)^12 ∧
           ‖g (gridAffineX C₀ (aff (P i) - aff (marks pts i j)))‖ < (p:ℝ)^12 := by
  intro a P i
  have small (r : B) (hr : r ∈ orbitDeleted pts i) :
      ‖g (gridAffineX C₀ (aff (P i-r)))‖ < (p:ℝ)^12 := by
    apply gridOutsideNorm C₀ M g h1 h2 h3 h4 h6 p a1 a2 H mem
    intro h
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,r,hr,h⟩)
  have h0 : (0:B) ∈ orbitDeleted pts i := by cases i <;> simp [orbitDeleted]
  refine ⟨by simpa only [sub_zero] using small 0 h0,?_⟩
  intro j
  have hr : marks pts i j ∈ orbitDeleted pts i ∧ -marks pts i j ∈ orbitDeleted pts i := by
    cases i with
    | inr k => exact Empty.elim j
    | inl k =>
      rw [orbitDeleted_mem,orbitDeleted_mem]
      exact ⟨.inr ⟨j,.inl rfl⟩,.inr ⟨j,.inr rfl⟩⟩
  exact ⟨by simpa only [sub_neg_eq_add,map_add] using small _ hr.2,
    by simpa only [map_sub] using small _ hr.1⟩
#print axioms gridOrbitBound
end Q484.Height
