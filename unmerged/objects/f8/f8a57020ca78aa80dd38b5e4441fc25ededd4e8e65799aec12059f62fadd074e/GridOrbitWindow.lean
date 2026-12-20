import Q484.HeightFull.GridOrbitBound
import Q484.HeightFull.MarkedUnitPairClear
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
open MarkedProjection
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
    {J : I → Type} [∀ i, Fintype (J i)]

omit h1 h2 h3 h4 h6 in
theorem gridSlopeCover (pts : ∀ i, J i → B) (i : I) (q : B) (t : Fin 3 → B)
    (cover : MarkedUnit.slopeWindow q t ⊆ orbitDeleted pts (.inl i)) :
    ∀ w ∈ MarkedUnit.slopeWindow q t, -w ∈ orbitDeleted pts (.inl i) :=
  fun w hw => cover (MarkedUnit.slopeWindow_neg q t w hw)
#print axioms gridSlopeCover

theorem gridOrbitWindow (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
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
    ∀ i (W : Finset B), (∀ w ∈ W, -w ∈ orbitDeleted pts i) →
      ∀ w ∈ W, ‖g (gridAffineX C₀ (aff (P i) + aff w))‖ < (p:ℝ)^12 := by
  intro a P i W cover w hw
  rw [← map_add, ← sub_neg_eq_add]
  apply gridOutsideNorm C₀ M g h1 h2 h3 h4 h6 p a1 a2 H mem
  intro h
  exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,-w,cover w hw,h⟩)
#print axioms gridOrbitWindow
end Q484.Height

