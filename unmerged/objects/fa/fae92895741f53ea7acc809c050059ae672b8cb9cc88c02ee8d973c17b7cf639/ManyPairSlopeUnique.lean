import Q484.CrystalFull.JetModelSlopePeriod
namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.CrystalFull
set_option maxHeartbeats 1500000
variable {k F : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)

theorem manyPairSlopeUnique (pos : 0 < N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (b c : D.toAffine.Point → F) (hb : JetModelSlopeLaw D E e b)
    (hc : JetModelSlopeLaw D E e c)
    (T : D.toAffine.Point) (ht : N • T = 0) (nt : T ≠ 0) : b T = c T := by
  obtain ⟨R,hr,out⟩ := trace_slope_outside card T ht nt pos
  have tel := trace_slope_telescope (fun p => b p - c p) R T N (fun _ => (0:F)) ht (by
    intro n _
    obtain ⟨ne,ht',hn,_⟩ := trace_slope_orbit_outside ht out n
    rw [add_nsmul,one_nsmul,← add_assoc]
    have kill : N • (R + n • T) = 0 := by
      rw [nsmul_add,← mul_nsmul,Nat.mul_comm n N,mul_nsmul,ht,hr,nsmul_zero,add_zero]
    have sep := (trace_slope_coordinate D.toAffine T _ nt ne ht' hn).symm
    obtain ⟨_,_,_,_,_,b₁,b₂,b₃,b₄⟩ := hb _ _ kill ht ne nt sep
    obtain ⟨_,_,_,_,_,c₁,c₂,c₃,c₄⟩ := hc _ _ kill ht ne nt sep
    linear_combination b₃ - b₁ - b₂ - b₄ - c₃ + c₁ + c₂ + c₄)
  rw [Finset.sum_const_zero] at tel
  exact sub_eq_zero.mp ((mul_eq_zero.mp tel).resolve_left (Nat.cast_ne_zero.mpr pos.ne'))
#print axioms manyPairSlopeUnique
end Q484.JointCrystal
