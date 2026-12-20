import Q484.HeightFull.RankArchTorusSlope
import Q484.HeightFull.LongSlopeShort
import Q484.HeightFull.LongDiskVector
namespace Q484.Height
open Q484.HeightDisk Q484.Crystal Q484.HeightFull.MarkedArchSigmaData WeierstrassCurve.Affine
variable {A F K : Type} [AddCommGroup A] [Field F] [Field K] [CharZero K] [DecidableEq K]
set_option maxHeartbeats 3000000
theorem rankArchTorusLongSlope (σ : F →+* K) (g₂ : F) (x y : A → F) (a c : A)
    (E : WeierstrassCurve K) [E.IsElliptic] (P Q : E.toAffine.Point)
    (hp : P ≠ 0) (hq : Q ≠ 0) (ho : P ≠ -Q)
    (hg : σ g₂ = E.c₄/12)
    (hx : σ (x a) = affineCoords E.toAffine P false + E.b₂/12)
    (hy : σ (y a) = 2*affineCoords E.toAffine P true + E.a₁*affineCoords E.toAffine P false + E.a₃)
    (hu : σ (x c) = affineCoords E.toAffine Q false + E.b₂/12)
    (hv : σ (y c) = 2*affineCoords E.toAffine Q true + E.a₁*affineCoords E.toAffine Q false + E.a₃) :
    longDiskSlope E P Q = σ (algebraicSlope g₂ x y a c) := by
  by_cases same : P = Q
  · subst P
    have eq : x a = x c := σ.injective (hx.trans hu.symm)
    rw [algebraicSlope,if_pos eq,map_div₀,map_sub,map_mul,map_pow,map_ofNat,map_div₀,
      map_ofNat,map_mul,map_ofNat,hg,hu,hv]
    have ns : Q+Q ≠ 0 := fun h => ho (eq_neg_of_add_eq_zero_left h)
    rw [longDiskSlope,if_neg (by simp [hq,ns])]
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v h =>
      have ne : v ≠ E.toAffine.negY u v := by
        intro he
        exact ns (Point.add_of_Y_eq rfl he)
      have hd : v - E.toAffine.negY u v ≠ 0 := sub_ne_zero.mpr ne
      have den : 2*v+E.a₁*u+E.a₃ = v - E.toAffine.negY u v := by rw [negY]; ring
      change E.toAffine.slope u u v v + E.a₁/2 =
        (6*(u+E.b₂/12)^2-E.c₄/12/2)/(2*(2*v+E.a₁*u+E.a₃))
      rw [slope_of_Y_ne rfl ne,den]
      field_simp
      simp only [negY,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
      ring
  have ne : x a ≠ x c := by
    intro eq
    have h := (hx.symm.trans (congrArg σ eq)).trans hu
    exact (trace_slope_coordinate E.toAffine Q P hq hp same ho).symm (add_right_cancel h)
  rw [algebraicSlope,if_neg ne,map_div₀,map_mul,map_ofNat,map_sub,map_sub,hx,hy,hu,hv]
  exact longDiskSlopeShort E P Q hp hq same ho
#print axioms rankArchTorusLongSlope
end Q484.Height
