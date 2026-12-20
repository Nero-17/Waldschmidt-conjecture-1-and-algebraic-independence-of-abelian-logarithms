import Q484.CrystalFull.TransportModelSquare20
import Q484.CrystalFull.TransportModelQuot20
import Q484.CrystalFull.TransportModelOpposite20
import Q484.CrystalFull.TransportFreeBaseRel20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 2200000
theorem pdEdgeClosed20 {R D C : Type u} [CommRing R] [CommRing D] [CommRing C]
    [Algebra R D] [Algebra R C] {J : Ideal D} {N : ℕ}
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing C] [IsScalarTower R W.CoordinateRing C]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    (e : DividedPowers J) (a b : C →ₐ[R] D) (ab : ∀ x, a x - b x ∈ J)
    (pos : 0 < N) (hN : (N : D) = 0) (c : C) (ω η : Ω[C⁄R])
    (hc : η - ω - KaehlerDifferential.D R C c = 0) (t : D)
    (ht : pdEdgeRead20 e a b pos c ω t) :
    KaehlerDifferential.D R D t + freeFormPull b ω - freeFormPull a η ∈ freePDRelations R e := by
  apply pdModelQuot20 e a b t η ω
  intro M hM hR hD tower δ hd
  obtain ⟨mo,central,⟨tower'⟩⟩ := pdModelOpposite20 (R:=R) (D:=D) (M:=M)
  letI := mo
  letI := central
  letI := tower'
  have hη : η = KaehlerDifferential.D R C c + ω := sub_eq_iff_eq_add.mp (sub_eq_zero.mp hc)
  rw [pdEdgeSquare20 W e a b ab pos hN c ω t ht δ hd,hη,map_add,freeFormPull_D,
    map_sub,map_add,δ.liftKaehlerDifferential_comp_D]
#print axioms pdEdgeClosed20
end Q484.CrystalFull
