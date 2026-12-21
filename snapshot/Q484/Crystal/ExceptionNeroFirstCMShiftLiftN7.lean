import Q484.Crystal.ExceptionNeroFirstCMShiftSquareN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftLift {O K k : Type} [CommRing O] [Field K] [CharZero K] [Field k]
    [CharP k 3] [Algebra O K] [Algebra O k]
    (z : O) (hz : z^2+z+1=0) (h16 : IsUnit (16:O))
    (ζ : K) (hzK : ζ^2+ζ+1=0) (hζ : algebraMap O K z = ζ)
    (D : WeierstrassCurve.Affine k) [D.IsElliptic] (hD : D = ⟨0,0,0,-1,0⟩) :
    let W := firstCMCurve z
    let V := firstCMCurve ζ
    letI : V.IsElliptic := firstCMCurveEllipticN7 ζ hzK
    let P := Classical.choose (firstCMShiftCover ζ hzK)
    ∃ (Q : PrimitiveCover O W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
      W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) Unit Unit (Unit ⊕ Unit))
      (f : D.CoordinateRing →ₐ[k] D.CoordinateRing)
      (g : pdInfinityRing D →ₐ[k] pdInfinityRing D),
      firstCMShiftIsLift W V (Q.left.f ()) (Q.right.f ()) (P.left.f ()) (P.right.f ()) ∧
      firstCMShiftIsLift W D (Q.left.f ()) (Q.right.f ()) f g ∧
      f (traceFrobX D) = traceFrobX D + 1 ∧ f (traceFrobY D) = traceFrobY D ∧
      g (traceFrobT D) = traceFrobT D + traceFrobZ D ∧ g (traceFrobZ D) = traceFrobZ D := by
  intro W V
  letI : V.IsElliptic := firstCMCurveEllipticN7 ζ hzK
  intro P
  letI : W.IsElliptic := by
    constructor
    rw [firstCMCurveDeltaN7 z hz]
    exact h16
  obtain ⟨Q,_,qx,qy,qt,qz⟩ := firstCMShiftCover z hz
  obtain ⟨_,px,py,pt,pz⟩ := Classical.choose_spec (firstCMShiftCover ζ hzK)
  have eq : W.map (algebraMap O K) = V := by
    rw [WeierstrassCurve.ext_iff]
    simp [W,V,firstCMCurve,hζ]
  have h3 : z^3=1 := by linear_combination (z-1)*hz
  have eqD : W.map (algebraMap O k) = D := (firstCMCurveRed (algebraMap O k) z h3).1.trans hD.symm
  have u := firstCMPositive (algebraMap O k) z h3 0
  simp only [map_mul,map_add,map_zero,map_one,zero_add,mul_one] at u
  have hs : ∃ (f : D.CoordinateRing →ₐ[k] D.CoordinateRing)
      (g : pdInfinityRing D →ₐ[k] pdInfinityRing D),
      f (traceFrobX D) = traceFrobX D + 1 ∧ f (traceFrobY D) = traceFrobY D ∧
      g (traceFrobT D) = traceFrobT D + traceFrobZ D ∧ g (traceFrobZ D) = traceFrobZ D := by
    have hv : (1:k)^2 + 1 + 1 = 0 := by
      have hc : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
      linear_combination hc
    have eD : D = firstCMCurve (1:k) := by rw [hD]; simp [firstCMCurve]
    clear eqD hD
    subst D
    obtain ⟨S,_,sx,sy,st,sz⟩ := firstCMShiftCover (1:k) hv
    exact ⟨S.left.f (),S.right.f (),by simpa using sx,sy,by simpa using st,sz⟩
  obtain ⟨f,g,fx,fy,gt,gz⟩ := hs
  refine ⟨Q,f,g,?_,?_,fx,fy,gt,gz⟩
  · exact firstCMShiftSquare W V eq (z^2) _ _ _ _ qx qy qt qz
      (by rw [map_pow,hζ]; exact px) py (by rw [map_pow,hζ]; exact pt) pz
  · exact firstCMShiftSquare W D eqD (z^2) _ _ _ _ qx qy qt qz
      (by rw [u,map_one,one_mul]; exact fx) fy (by rw [u,map_one,one_mul]; exact gt) gz
#print axioms firstCMShiftLift
end Q484.Crystal.NeroFirstCopy