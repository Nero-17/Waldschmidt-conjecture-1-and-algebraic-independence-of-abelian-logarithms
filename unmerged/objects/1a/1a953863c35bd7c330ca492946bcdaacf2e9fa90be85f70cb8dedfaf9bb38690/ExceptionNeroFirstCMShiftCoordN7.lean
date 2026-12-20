import Q484.Crystal.ExceptionNeroFirstCMShiftCubeIterN7
namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential
noncomputable section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

def firstCMShiftCoordN7 (ζ : R) (hz : ζ^2 + ζ + 1 = 0) (a : ℕ) (ha : (3 : R)^a = 0)
    (d : Derivation R A A) (bij : Function.Bijective d.liftKaehlerDifferential)
    (hc : ∀ y : A, Ideal.Quotient.mk (Ideal.span ({algebraMap R A (ζ-1)} : Set A))
      (d (d (d y))) = 0) : PDCoordinate R A where
  coeff := LinearEquiv.ofBijective _ bij
  nilpotent y := by
    refine ⟨6*a,?_⟩
    have he : (d.liftKaehlerDifferential.restrictScalars R).comp
        (D R A).toLinearMap = d.toLinearMap :=
      LinearMap.ext fun t => d.liftKaehlerDifferential_comp_D t
    have h : (3 : A)^a = 0 := by simpa only [map_pow,map_ofNat,map_zero] using congrArg (algebraMap R A) ha
    have nil := firstCMShiftCubeIterN7 ζ hz a h d.toLinearMap
      (fun t => Ideal.Quotient.eq_zero_iff_mem.mp (hc t))
    change (((d.liftKaehlerDifferential.restrictScalars R).comp
      (D R A).toLinearMap) ^ (6*a)) y = 0
    rw [he,nil,LinearMap.zero_apply]

#print axioms firstCMShiftCoordN7
end
end Q484.Crystal.NeroFirstCopy
