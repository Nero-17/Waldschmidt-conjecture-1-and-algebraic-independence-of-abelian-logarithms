import Q484.Crystal.ExceptionNeroFirstChartActual
import Q484.Crystal.ExceptionNeroFirstCechAction

namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential MulOpposite
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency true

theorem firstCechCM {R S H : Type} [Field R] [CharZero R]
    [Ring S] [Algebra ℚ S] [AddCommGroup H] [Module R H] {L M J : Type*}
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
      W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) L M J)
    (i : L) (j : M) (z : R) (hz : z^2 = -3)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₄ : W.a₄ = 0)
    (h : ∀ x y, P.left.pull i (x • D R W.CoordinateRing y) =
      P.left.f i x • D R W.CoordinateRing (P.left.f i y))
    (hx : P.left.f i (traceFrobX W) = algebraMap R W.CoordinateRing ((z-1)/2) * traceFrobX W)
    (hy : P.left.f i (traceFrobY W) = traceFrobY W)
    (e : (R × R) ≃ₗ[R] H) (p : Sᵐᵒᵖ →+* Module.End R H)
    (hp : Function.Injective p) (ζ : S)
    (nat : ∀ x, (traceTransportBasis W).equiv (e.symm (p (op ζ) (e x))) =
      P.homologyMap i j ((traceTransportBasis W).equiv x)) :
    ∃ ρ : S →ₐ[ℚ] Matrix (Fin 2) (Fin 2) R, Function.Injective ρ ∧
      (∀ d (T : Module.End R (R × R)), (∀ x, p (op d) (e x) = e (T x)) →
        ρ d = traceTransportRowMatrix T) ∧ ρ (2*ζ+1) = !![z,0;0,-z] := by
  obtain ⟨ρ,inj,rows⟩ := firstCechAction e p hp
  refine ⟨ρ,inj,rows,?_⟩
  let u := (z-1)/2
  have hu : u^3 = 1 := by unfold u; linear_combination (z-3) * hz / 8
  have act : ρ ζ = !![u,0;0,u^2] := by
    rw [rows ζ (traceAffineCoords W W P i j) (by
      intro x
      apply e.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      apply (traceTransportBasis W).equiv.injective
      rw [nat]
      simp [traceAffineCoords])]
    exact neroFirstChartActual W P i j u hu h₁ h₂ h₄ h hx hy
  rw [map_add,map_mul,map_ofNat,map_one,act]
  have hz0 : 2*u+1=z := by unfold u; ring
  have hz1 : 2*u^2+1= -z := by unfold u; linear_combination hz / 2
  rw [show (2 : Matrix (Fin 2) (Fin 2) R) = 1+1 by norm_num,add_mul,one_mul]
  ext a b
  fin_cases a <;> fin_cases b <;> simp only [Matrix.add_apply] <;> simp [← two_mul,hz0,hz1]

#print axioms firstCechCM
end Q484.Crystal.NeroFirstCopy
