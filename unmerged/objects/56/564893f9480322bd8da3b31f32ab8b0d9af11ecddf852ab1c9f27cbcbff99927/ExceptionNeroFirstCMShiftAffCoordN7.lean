import Q484.Crystal.ExceptionNeroFirstCMShiftCubeAffN7
import Q484.Crystal.ExceptionNeroFirstCMShiftInfCoordN7
import Q484.Crystal.PDAffineCoordinate

namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential
set_option maxHeartbeats 5200000

theorem firstCMShiftAffCoordN7 {R : Type} [CommRing R] (ζ : R)
    (hζ : ζ^2 + ζ + 1 = 0) [(firstCMCurve ζ).IsElliptic]
    (n : ℕ) (hn : (3 : R)^n = 0) :
    let W := firstCMCurve ζ
    Nonempty (PDCoordinate R W.CoordinateRing) ∧
    Nonempty (PDCoordinate R (pdAffineIntersection W)) := by
  intro W
  have nil (A : Type) [CommRing A] [Algebra R A] : (3 : A)^n = 0 := by
    simpa only [map_pow,map_ofNat,map_zero] using congrArg (algebraMap R A) hn
  constructor
  · obtain ⟨ω,d,hx,hy,hω,hbij⟩ := trace_basis_u_differential_deriv W
    have hw : ω = traceAffineOmega W := by
      have unique {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
          {a b : B} (cop : IsCoprime a b) {v w : M}
          (hb : b • v = b • w) (ha : (-a) • v = (-a) • w) : v = w := by
        obtain ⟨r,s,h⟩ := cop
        rw [neg_smul,neg_smul,neg_inj] at ha
        calc
          v = (r*a+s*b) • v := by rw [h,one_smul]
          _ = (r*a+s*b) • w := by
            rw [add_smul,add_smul,mul_smul,mul_smul,ha,hb,mul_smul,mul_smul]
          _ = w := by rw [h,one_smul]
      apply unique (smooth_partials_coprime _ (trace_transport_frob_basis_affine W))
      · exact hx.symm.trans (trace_affine_omega_dx W)
      · rw [neg_sub]
        exact hy.symm.trans (trace_affine_omega_dy W)
    rw [hw] at hω
    have hnD := firstCMShiftCubeAffN7 ζ hζ n (nil W.CoordinateRing) d hω
      (AlgHom.id R W.CoordinateRing) d (fun _ => rfl)
      (firstCMBivariateGen W.polynomial)
    refine ⟨⟨LinearEquiv.ofBijective _ hbij,fun y => ⟨6*n,?_⟩⟩⟩
    have he : (d.liftKaehlerDifferential.restrictScalars R).comp
        (D R W.CoordinateRing).toLinearMap = d.toLinearMap :=
      LinearMap.ext fun t => d.liftKaehlerDifferential_comp_D t
    change (((d.liftKaehlerDifferential.restrictScalars R).comp
      (D R W.CoordinateRing).toLinearMap) ^ (6*n)) y = 0
    rw [he,hnD,LinearMap.zero_apply]
  · let A := pdAffineIntersection W
    let M := Submonoid.powers (traceFrobY W)
    have hY : IsUnit (algebraMap W.CoordinateRing A (traceFrobY W)) :=
      IsLocalization.map_units A (⟨traceFrobY W,1,pow_one _⟩ : M)
    have h₂ : IsUnit (2 : A) := by
      have h₃ : IsNilpotent (3 : A) := ⟨n,nil A⟩
      rw [show (2 : A) = -(1-3) by ring]
      exact h₃.isUnit_one_sub.neg
    have hfy : IsUnit (algebraMap W.CoordinateRing A (pdFy W)) := by
      have e : pdFy W = 2 * traceFrobY W := by
        change 2 * traceFrobY W + algebraMap R W.CoordinateRing 0 * traceFrobX W + algebraMap R W.CoordinateRing 0 = _
        rw [map_zero,zero_mul,add_zero,add_zero]
      rw [e,map_mul,map_ofNat]
      exact h₂.mul hY
    obtain ⟨d,hd⟩ := pdLocDeriv_x W A M hfy
    have gen := pdLocGen_x W A M (pdLocEquation W A) (by
      simpa only [pdFy,map_add,map_mul,map_ofNat,← IsScalarTower.algebraMap_apply] using hfy)
    exact ⟨pdCoordinateOfDerivation d _ hd gen 3 (by decide) n (nil A)⟩

#print axioms firstCMShiftAffCoordN7
end Q484.Crystal.NeroFirstCopy


