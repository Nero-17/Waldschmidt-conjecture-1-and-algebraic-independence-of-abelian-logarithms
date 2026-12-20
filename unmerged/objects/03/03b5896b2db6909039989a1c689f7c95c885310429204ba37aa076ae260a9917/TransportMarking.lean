import Q484.CrystalFull.TransportMarkingCoeffs
import Q484.Crystal.TraceLinearEquiv

namespace Q484.Crystal
open WeierstrassCurve
variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k]
    (V W : WeierstrassCurve k) [V.IsElliptic] [W.IsElliptic]
    (e : V.toAffine.Point ≃+ W.toAffine.Point)
set_option maxHeartbeats 2400000

theorem transport_marking_scale (a b c d t : k)
    (h : ∀ p : V.toAffine.Point, p ≠ 0 →
      affineCoords W.toAffine (e p) false = a * affineCoords V.toAffine p false + b ∧
      affineCoords W.toAffine (e p) true = c * affineCoords V.toAffine p true +
        d * affineCoords V.toAffine p false + t) :
    a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 := by
  haveI : Infinite W.toAffine.Point := infinite_affine_points W.toAffine
  have ha : a ≠ 0 := by
    obtain ⟨q,hq,hn,_⟩ := (trace_no_two_torsion W.toAffine b).exists
    have ne : e.symm q ≠ 0 := fun hz => hq (e.symm.injective (hz.trans (map_zero _).symm))
    intro hz
    have eq := (h _ ne).1
    rw [e.apply_symm_apply,hz,zero_mul,zero_add] at eq
    exact hn eq
  have eq : c^2 = a^3 := by
    apply sub_eq_zero.mp
    refine (transport_marking_coeffs V.toAffine (c^2-a^3)
      (d^2+W.a₁*a*d-3*a^2*b-W.a₂*a^2+c^2*V.a₂)
      (2*d*t+W.a₁*(a*t+b*d)+W.a₃*d-3*a*b^2-2*W.a₂*a*b-W.a₄*a+c^2*V.a₄)
      (t^2+W.a₁*b*t+W.a₃*t-b^3-W.a₂*b^2-W.a₄*b-W.a₆+c^2*V.a₆)
      (2*c*d+W.a₁*a*c-c^2*V.a₁)
      (2*c*t+W.a₁*b*c+W.a₃*c-c^2*V.a₃) ?_).1
    intro p hp
    have ne : e p ≠ 0 := fun hz => hp (e.injective (hz.trans (map_zero _).symm))
    have p1 := transport_marking_equation V.toAffine p hp
    have p2 := transport_marking_equation W.toAffine (e p) ne
    dsimp only [toAffine] at p1 p2 ⊢
    rw [(h p hp).1,(h p hp).2] at p2
    linear_combination p2 - c^2*p1
  refine ⟨ha,?_,eq⟩
  intro hc
  exact pow_ne_zero 3 ha (by rw [← eq,hc]; norm_num)

theorem transport_marking_eq (v : VariableChange k)
    (hx : ∀ p : V.toAffine.Point, p ≠ 0 →
      affineCoords W.toAffine (e p) false = traceChangeX v (affineCoords V.toAffine p false))
    (hy : ∀ p : V.toAffine.Point, p ≠ 0 →
      affineCoords W.toAffine (e p) true = traceChangeY v (affineCoords V.toAffine p false)
        (affineCoords V.toAffine p true)) : v • V = W := by
  let D := v • V
  have eq := transport_marking_coeffs W.toAffine 0 (W.a₂-D.a₂) (W.a₄-D.a₄) (W.a₆-D.a₆)
    (D.a₁-W.a₁) (D.a₃-W.a₃)
  have ev : ∀ q : W.toAffine.Point, q ≠ 0 → D.toAffine.Equation
      (affineCoords W.toAffine q false) (affineCoords W.toAffine q true) := by
    intro q hq
    obtain ⟨p,rfl⟩ := e.surjective q
    have hp : p ≠ 0 := fun hz => hq (hz ▸ map_zero _)
    rw [hx p hp,hy p hp]
    cases p with
    | zero => exact (hp rfl).elim
    | some x y h => exact ((trace_change_iff V v x y).mpr h).1
  obtain ⟨_,h₂,h₄,h₆,h₁,h₃⟩ := eq (by
    intro q hq
    have d := ev q hq
    rw [Affine.equation_iff] at d
    have w := transport_marking_equation W.toAffine q hq
    dsimp only [toAffine] at d w ⊢
    linear_combination d-w)
  exact WeierstrassCurve.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂).symm
    (sub_eq_zero.mp h₃) (sub_eq_zero.mp h₄).symm (sub_eq_zero.mp h₆).symm

end Q484.Crystal
