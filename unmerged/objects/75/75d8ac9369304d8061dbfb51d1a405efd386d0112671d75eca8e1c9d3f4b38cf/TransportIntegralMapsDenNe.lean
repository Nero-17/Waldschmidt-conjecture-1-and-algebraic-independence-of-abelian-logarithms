import Q484.CrystalFull.TransportIntegralMapsActual
namespace Q484.Crystal
open Polynomial WeierstrassCurve
universe u
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
variable (W : WeierstrassCurve.Affine R)
set_option maxHeartbeats 1600000
theorem transport_integral_maps_den_ne (K : Type u) [Field K] [Algebra R K] [IsAlgClosed K] (e d : W.CoordinateRing)
    (cp : IsCoprime (traceFrobY W * e) d) : d ≠ 0 := by
  let G := W.map (algebraMap R K)
  let p : K[X] := X^3 + C G.a₂ * X^2 + C G.a₄ * X + C G.a₆
  have hp : p.degree ≠ 0 := by
    intro he
    have h := coeff_eq_zero_of_natDegree_lt (p:=p) (n:=3)
      (by rw [natDegree_eq_zero_iff_degree_le_zero.mpr he.le]; decide)
    simp [p,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C] at h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p hp
  have h : G.Equation x 0 := by
    rw [Affine.equation_iff']
    simp only [Polynomial.IsRoot,p,eval_add,eval_pow,eval_mul,eval_C,eval_X] at hx
    simp [hx]
  obtain ⟨a,_,ha⟩ := trace_transport_u_lift W x 0 h
  change a (traceFrobY W) = 0 at ha
  intro hd
  obtain ⟨r,s,eq⟩ := cp
  have t := congrArg a eq
  simp [ha,hd] at t
#print axioms transport_integral_maps_den_ne
end Q484.Crystal
