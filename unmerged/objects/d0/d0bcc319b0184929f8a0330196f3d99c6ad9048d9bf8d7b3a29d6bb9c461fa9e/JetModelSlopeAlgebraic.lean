import Q484.CrystalFull.JetModelSecantDescend
import Q484.CrystalFull.JetModelSlope
namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 1800000
theorem jetModelSlope_algebraic {k F : Type} [Field k] [DecidableEq k]
    [Field F] [DecidableEq F] [CharZero F]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) [E.IsElliptic] {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (pos : 0 < N) (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2) :
    ∃ b : D.toAffine.Point → F, JetModelSlopeLaw D E e b := by
  classical
  let H := killedBy N D.toAffine.Point
  letI : Finite H := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero _ pos.ne'))
  let f := jetLabelLift e
  obtain ⟨b,hb⟩ := jetSec_descend E.toAffine f
  let B (P : D.toAffine.Point) := if h : N • P = 0 then b ⟨P,h⟩ + E.a₁/2 else 0
  refine ⟨B,?_⟩
  intro T U ht hu nt nu sep
  let t : H := ⟨T,ht⟩
  let u : H := ⟨U,hu⟩
  have inj : Function.Injective f := jetLabelLift_inj e
  have nT : f t ≠ 0 := fun h => nt (congrArg Subtype.val (inj (h.trans (map_zero f).symm)))
  have nU : f u ≠ 0 := fun h => nu (congrArg Subtype.val (inj (h.trans (map_zero f).symm)))
  have diff : affineCoords E.toAffine (f t) false ≠ affineCoords E.toAffine (f u) false := by
    intro h
    apply sep
    apply (trace_slope_coordinate_iff D.toAffine _ _ nt nu).mpr
    rcases (trace_slope_coordinate_iff E.toAffine _ _ nT nU).mp h with h|h
    · exact .inl (congrArg Subtype.val (inj h))
    · rw [← map_neg] at h
      exact .inr (congrArg Subtype.val (inj h))
  have sum := hb t u nT nU diff
  have add : N • (T+U) = 0 := by rw [nsmul_add,ht,hu,add_zero]
  have law : B T + B U - B (T+U) = jetSec E.toAffine (f t) (f u) + E.a₁/2 := by
    simp only [B,dif_pos ht,dif_pos hu,dif_pos add]
    change b t + E.a₁/2 + (b u + E.a₁/2) - (b (t+u) + E.a₁/2) = _
    linear_combination sum
  refine ⟨B T,B U,0,0,B T+B U-B (T+U),by ring,by ring,by ring,?_⟩
  rw [law,sub_zero,sub_zero,jetLabelPoint_val e _ ht,jetLabelPoint_val e _ hu]
  change jetSec E.toAffine (f t) (f u) + E.a₁/2 =
    ((2*affineCoords E.toAffine (f t) true + E.a₁*affineCoords E.toAffine (f t) false + E.a₃) -
      (2*affineCoords E.toAffine (f u) true + E.a₁*affineCoords E.toAffine (f u) false + E.a₃)) /
      (2*((affineCoords E.toAffine (f t) false + E.b₂/12) -
        (affineCoords E.toAffine (f u) false + E.b₂/12)))
  rw [show (affineCoords E.toAffine (f t) false + E.b₂/12) - (affineCoords E.toAffine (f u) false + E.b₂/12) = affineCoords E.toAffine (f t) false - affineCoords E.toAffine (f u) false by ring,jetSec]
  have nz := sub_ne_zero.mpr diff
  rw [eq_div_iff (mul_ne_zero (by norm_num : (2:F) ≠ 0) nz),add_mul,← mul_assoc, mul_right_comm,
    div_mul_cancel₀ _ nz]
  ring
end Q484.CrystalFull
