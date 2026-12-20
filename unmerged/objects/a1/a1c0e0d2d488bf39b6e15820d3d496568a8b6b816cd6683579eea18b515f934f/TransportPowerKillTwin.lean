import Q484.CrystalFull.TransportPowerKillExtendAll
import Q484.CrystalFull.TransportLiftSquareSource
namespace Q484.Crystal
universe u
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
theorem transport_reference_extend_eq (W : WeierstrassCurve.Affine R) (D : WeierstrassCurve.Affine K) (eq : (W.map (algebraMap R K)) = D)
   {V JW U S : Type u} [CommRing V] [CommRing JW]
  [CommRing U] [CommRing S]
  [Algebra R V] [Algebra R JW]
  [Algebra R U] [Algebra R S]
  [Algebra W.CoordinateRing JW] [Algebra (pdInfinityRing W) JW] [Algebra V JW] [Algebra (pdAffineIntersection W) JW] [Algebra (pdInfinityRing W) V]
  [IsScalarTower R W.CoordinateRing JW] [IsScalarTower R (pdInfinityRing W) JW] [IsScalarTower R V JW]
  [IsScalarTower R (pdAffineIntersection W) JW] [IsScalarTower R (pdInfinityRing W) V]
  [IsScalarTower W.CoordinateRing (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) V JW]
  [Algebra V S] [Algebra W.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W.CoordinateRing U]
  [IsScalarTower R V S] [IsScalarTower R W.CoordinateRing S] [IsScalarTower R U S]
  [IsScalarTower R JW S] [IsScalarTower R W.CoordinateRing U]
  [IsScalarTower V JW S] [IsScalarTower W.CoordinateRing JW S] [IsScalarTower W.CoordinateRing U S]
   {V₀ JW₀ U₀ S₀ : Type u} [CommRing V₀] [CommRing JW₀]
  [CommRing U₀] [CommRing S₀]
  [Algebra K V₀] [Algebra K JW₀]
  [Algebra K U₀] [Algebra K S₀]
  [Algebra D.CoordinateRing JW₀] [Algebra (pdInfinityRing D) JW₀] [Algebra V₀ JW₀] [Algebra (pdAffineIntersection D) JW₀] [Algebra (pdInfinityRing D) V₀]
  [IsScalarTower K D.CoordinateRing JW₀] [IsScalarTower K (pdInfinityRing D) JW₀] [IsScalarTower K V₀ JW₀]
  [IsScalarTower K (pdAffineIntersection D) JW₀] [IsScalarTower K (pdInfinityRing D) V₀]
  [IsScalarTower D.CoordinateRing (pdAffineIntersection D) JW₀] [IsScalarTower (pdInfinityRing D) (pdAffineIntersection D) JW₀] [IsScalarTower (pdInfinityRing D) V₀ JW₀]
  [Algebra V₀ S₀] [Algebra D.CoordinateRing S₀] [Algebra U₀ S₀] [Algebra JW₀ S₀] [Algebra D.CoordinateRing U₀]
  [IsScalarTower K V₀ S₀] [IsScalarTower K D.CoordinateRing S₀] [IsScalarTower K U₀ S₀]
  [IsScalarTower K JW₀ S₀] [IsScalarTower K D.CoordinateRing U₀]
  [IsScalarTower V₀ JW₀ S₀] [IsScalarTower D.CoordinateRing JW₀ S₀] [IsScalarTower D.CoordinateRing U₀ S₀]

    [Algebra R U₀] [Algebra R V₀] [Algebra R S₀]
    [IsScalarTower R K U₀] [IsScalarTower R K V₀] [IsScalarTower R K S₀]
    [IsScalarTower R D.CoordinateRing U₀] [IsScalarTower R D.CoordinateRing S₀]
    [IsScalarTower R (pdInfinityRing D) V₀]
    (d : W.CoordinateRing) (b : pdInfinityRing W) (h : W.CoordinateRing)
    (d₀ : D.CoordinateRing) (b₀ : pdInfinityRing D) (h₀ : D.CoordinateRing)
    (hd : (traceCurveExtension W K).affine d ≍ d₀)
    (hb : (traceCurveExtension W K).infinity b ≍ b₀)
    (hh : (traceCurveExtension W K).affine h ≍ h₀)
    [IsLocalization.Away d U] [IsLocalization.Away b V] [IsLocalization.Away h S]
    [IsLocalization.Away d₀ U₀] [IsLocalization.Away b₀ V₀] [IsLocalization.Away h₀ S₀]
    (wl : W.CoordinateRing →ₐ[R] U) (wr : pdInfinityRing W →ₐ[R] V)
    (wh : pdAffineIntersection W →ₐ[R] S)
    (wu : ∀ x, wh (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U S (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap W x) = algebraMap V S (wr x)) :
    ∃ (a : U →ₐ[R] U₀) (v : V →ₐ[R] V₀) (c : S →ₐ[R] S₀)
      (f : D.CoordinateRing →ₐ[K] U₀) (k : pdInfinityRing D →ₐ[K] V₀)
      (H : pdAffineIntersection D →ₐ[K] S₀),

      (∀ z, H (algebraMap D.CoordinateRing (pdAffineIntersection D) z) = algebraMap U₀ S₀ (f z)) ∧
      (∀ z, H (traceTransportOverlapMap D z) = algebraMap V₀ S₀ (k z)) ∧
      (∀ i, a (algebraMap W.CoordinateRing U (![traceFrobX W,traceFrobY W] i)) = algebraMap D.CoordinateRing U₀ (![traceFrobX D,traceFrobY D] i)) ∧
      (∀ i, a (wl (![traceFrobX W,traceFrobY W] i)) = f (![traceFrobX D,traceFrobY D] i)) ∧
      (∀ i, v (algebraMap (pdInfinityRing W) V (![traceFrobT W,traceFrobZ W] i)) = algebraMap (pdInfinityRing D) V₀ (![traceFrobT D,traceFrobZ D] i)) ∧
      (∀ i, v (wr (![traceFrobT W,traceFrobZ W] i)) = k (![traceFrobT D,traceFrobZ D] i)) := by
  subst D
  obtain ⟨a,v,c,f,k,H,ha,hv,hf,hk,left,right,_⟩ := transport_reference_extend (JW:=JW)
    (JW₀:=JW₀) (U₀:=U₀) (V₀:=V₀) (S₀:=S₀) W d b h d₀ b₀ h₀
      (eq_of_heq hd) (eq_of_heq hb) (eq_of_heq hh) wl wr wh wu wv
  refine ⟨a,v,c,f,k,H,left,right,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [ha,(traceCurveExtension W K).x,(traceCurveExtension W K).y]
  · intro i
    fin_cases i <;> simp [← hf,(traceCurveExtension W K).x,(traceCurveExtension W K).y]
  · intro i
    fin_cases i <;> simp [hv,(traceCurveExtension W K).t,(traceCurveExtension W K).z]
  · intro i
    fin_cases i <;> simp [← hk,(traceCurveExtension W K).t,(traceCurveExtension W K).z]
#print axioms transport_reference_extend_eq
end Q484.Crystal
