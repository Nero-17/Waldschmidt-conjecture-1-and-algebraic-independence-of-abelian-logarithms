import Q484.Crystal.ExceptionNeroFirstCMShiftCubeLocN7
import Q484.Crystal.ExceptionNeroFirstCMShiftCubeIterN7
import Q484.Crystal.ExceptionNeroFirstCMShiftCurveN7
import Q484.Crystal.TraceTransportAffineDelta

namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential
set_option maxHeartbeats 4000000

theorem firstCMShiftCubeAffN7 {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
    (ζ : O) (hζ : ζ^2 + ζ + 1 = 0) [(firstCMCurve ζ).IsElliptic]
    (n : ℕ) (hn : (3 : A)^n = 0) :
    let W := firstCMCurve ζ
    ∀ (δ : Derivation O W.CoordinateRing W.CoordinateRing)
      (_ : δ.liftKaehlerDifferential (traceAffineOmega W) = 1)
      (j : W.CoordinateRing →ₐ[O] A) (d : Derivation O A A)
      (_ : ∀ t, d (j t) = j (δ t))
      (_ : ∀ z : A, ∃ t ∈ Algebra.adjoin O ({j (traceFrobX W),j (traceFrobY W)} : Set A),
        IsUnit t ∧ z*t ∈ Algebra.adjoin O ({j (traceFrobX W),j (traceFrobY W)} : Set A)),
      d.toLinearMap^(6*n) = 0 := by
  intro W δ hδ j d hd gen
  let x := traceFrobX W
  let y := traceFrobY W
  let c := algebraMap O W.CoordinateRing (1-ζ^2)
  have dx : δ x = 2*y := by
    unfold x y
    rw [← δ.liftKaehlerDifferential_comp_D,trace_affine_omega_dx,map_smul,hδ,smul_eq_mul,mul_one]
    change 2 * traceFrobY W + algebraMap O W.CoordinateRing 0 * traceFrobX W + algebraMap O W.CoordinateRing 0 = _ 
    rw [map_zero,zero_mul,add_zero,add_zero]
  have dy : δ y = 3*(x*x) + 2*c*x + algebraMap O W.CoordinateRing (-ζ^2) := by
    unfold x y c
    rw [← δ.liftKaehlerDifferential_comp_D,trace_affine_omega_dy,map_smul,hδ,smul_eq_mul,mul_one]
    change 3*(traceFrobX W)^2 + 2*c*traceFrobX W + algebraMap O W.CoordinateRing (-ζ^2) - algebraMap O W.CoordinateRing 0 * traceFrobY W = _
    rw [map_zero,zero_mul,sub_zero,pow_two]
  have h₂ : δ 2 = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (2 : O)
  have h₃ : δ 3 = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (3 : O)
  have hc : δ c = 0 := δ.map_algebraMap _
  have dd : δ (δ y) = (3*(x+x)+2*c)*δ x := by
    rw [dy]
    simp only [map_add,Derivation.leibniz,smul_eq_mul,h₂,h₃,hc,Derivation.map_algebraMap]
    ring
  have tx : δ (δ (δ x)) = 2*((3*(x+x)+2*c)*δ x) := by
    rw [dx,Derivation.leibniz,h₂,smul_zero,add_zero,smul_eq_mul,
      Derivation.leibniz,h₂,smul_zero,add_zero,smul_eq_mul,dd,dx]
  have ty : δ (δ (δ y)) = (3*(x+x)+2*c)*δ (δ x) + δ x*(3*(δ x+δ x)) := by
    rw [dd]
    simp only [map_add,Derivation.leibniz,smul_eq_mul,h₂,h₃,hc]
    ring
  let I := Ideal.span ({algebraMap O A (ζ-1)} : Set A)
  let q := (Ideal.Quotient.mk I).comp j.toRingHom
  have kill (r : O) (hr : (ζ-1) ∣ r) : q (algebraMap O W.CoordinateRing r) = 0 := by
    change Ideal.Quotient.mk I (j (algebraMap O W.CoordinateRing r)) = 0
    rw [j.commutes]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr (map_dvd (algebraMap O A) hr)
  have q3 : q 3 = 0 := by
    simpa only [map_ofNat] using kill 3 ⟨-(ζ+2),by linear_combination hζ⟩
  have qc : q c = 0 := kill _ ⟨-(ζ+1),by ring⟩
  have hx : Ideal.Quotient.mk I (d (d (d (j x)))) = 0 := by
    rw [hd,hd,hd]
    change q (δ (δ (δ x))) = 0
    rw [tx]
    simp only [map_mul,map_add,q3,qc,zero_mul,mul_zero,zero_add]
  have hy : Ideal.Quotient.mk I (d (d (d (j y)))) = 0 := by
    rw [hd,hd,hd]
    change q (δ (δ (δ y))) = 0
    rw [ty]
    simp only [map_mul,map_add,q3,qc,zero_mul,mul_zero,zero_add]
  apply firstCMShiftCubeIterN7 ζ hζ n hn d.toLinearMap
  intro z
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact firstCMShiftCubeLocN7 d ζ hζ (j x) (j y) gen hx hy z

#print axioms firstCMShiftCubeAffN7
end Q484.Crystal.NeroFirstCopy



