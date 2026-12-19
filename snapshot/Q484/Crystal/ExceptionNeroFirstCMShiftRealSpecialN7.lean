import Q484.Crystal.ExceptionNeroFirstCMShiftRealN7
import Q484.Crystal.ExceptionNeroFirstCMShiftSquareN7

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftRealSpecial {R k : Type} [CommRing R] [Field k]
    [CharP k 3] [Algebra R k] (ζ : R) (hz : ζ^2+ζ+1=0)
    [(firstCMCurve ζ).IsElliptic]
    (D : WeierstrassCurve.Affine k) [D.IsElliptic] (hD : D = ⟨0,0,0,-1,0⟩) :
    let W := firstCMCurve ζ
    let P := Classical.choose (firstCMShiftReal ζ hz)
    ∃ (f : D.CoordinateRing →ₐ[k] D.CoordinateRing)
      (g : pdInfinityRing D →ₐ[k] pdInfinityRing D),
      firstCMShiftIsLift W D (P.left.f ()) (P.right.f ()) f g ∧
      f (traceFrobX D) = traceFrobX D + 1 ∧ f (traceFrobY D) = traceFrobY D ∧
      g (traceFrobT D) = traceFrobT D + traceFrobZ D ∧ g (traceFrobZ D) = traceFrobZ D := by
  intro W P
  obtain ⟨_,qx,qy,qt,qz,_,_⟩ := Classical.choose_spec (firstCMShiftReal ζ hz)
  have h3 : ζ^3=1 := by linear_combination (ζ-1)*hz
  have eqD : W.map (algebraMap R k) = D :=
    (firstCMCurveRed (algebraMap R k) ζ h3).1.trans hD.symm
  have u := firstCMPositive (algebraMap R k) ζ h3 0
  simp only [map_mul,map_add,map_zero,map_one,zero_add,mul_one] at u
  have hv : (1:k)^2 + 1 + 1 = 0 := by
    have hc : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
    linear_combination hc
  have eD : D = firstCMCurve (1:k) := by rw [hD]; simp [firstCMCurve]
  clear hD
  revert eqD
  subst D
  intro eqD
  obtain ⟨S,_,sx,sy,st,sz,_,_⟩ := firstCMShiftReal (1:k) hv
  simp only [one_pow,map_one,one_mul] at sx st
  refine ⟨S.left.f (),S.right.f (),?_,sx,sy,st,sz⟩
  exact firstCMShiftSquare W (firstCMCurve (1:k)) eqD (ζ^2) _ _ _ _ qx qy qt qz
    (by rw [u,map_one,one_mul]; exact sx) sy (by rw [u,map_one,one_mul]; exact st) sz

#print axioms firstCMShiftRealSpecial
end Q484.Crystal.NeroFirstCopy
