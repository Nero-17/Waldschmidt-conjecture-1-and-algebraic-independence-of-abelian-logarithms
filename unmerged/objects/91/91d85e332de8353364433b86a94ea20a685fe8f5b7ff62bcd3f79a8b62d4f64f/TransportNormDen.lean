import Q484.Crystal.TraceTransportAffineIndependent

namespace Q484.Crystal
open Polynomial WeierstrassCurve
variable {k : Type*} [Field k] [CharZero k] (W : WeierstrassCurve.Affine k) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "ι" => algebraMap k U
set_option maxHeartbeats 1800000

theorem transport_norm_den (d : U) (hd : d ≠ 0) :
    ∃ P : k[X], P ≠ 0 ∧ d ∣ aeval (traceFrobX W) P := by
  obtain ⟨δ,_,_,_,he⟩ := trace_transport_affine_delta W
  obtain ⟨P,Q,h⟩ := trace_transport_affine_expansion W d
  let y := 2*traceFrobY W+ι W.a₁*traceFrobX W+ι W.a₃
  let f : k[X] →ₐ[k] U := aeval (traceFrobX W)
  have hn : f P - y*f Q ≠ 0 := by
    intro z
    have e : f P + y*f (-Q) = 0 := by rw [map_neg,mul_neg,← sub_eq_add_neg]; exact z
    obtain ⟨a,b⟩ := trace_transport_affine_detect W P (-Q) e
    apply hd
    rw [h,a,neg_eq_zero.mp b,map_zero,mul_zero,add_zero]
  let N : k[X] := P^2 - (4*X^3+C W.b₂*X^2+2*C W.b₄*X+C W.b₆)*Q^2
  have eq : f N = d * (f P - y*f Q) := by
    simp only [N,f,map_sub,map_pow,map_mul,map_add,map_ofNat,aeval_X,aeval_C]
    rw [← he,h]
    unfold y
    ring
  refine ⟨N,?_,_,eq⟩
  intro z
  rw [z,map_zero] at eq
  exact mul_ne_zero hd hn eq.symm

end Q484.Crystal

