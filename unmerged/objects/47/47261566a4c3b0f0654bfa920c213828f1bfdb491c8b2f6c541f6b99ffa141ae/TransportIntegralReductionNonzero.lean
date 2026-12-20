import Q484.Crystal.TraceTransportBasisU
import Q484.CrystalFull.TransportIntegralReductionVertical
namespace Q484.Crystal
open Polynomial
universe u
theorem transport_reference_nonzero_d {k : Type u} [Field k] (E : WeierstrassCurve.Affine k)
    (e d : E.CoordinateRing) (h : IsCoprime (traceFrobY E * e) d) : d ≠ 0 := by
  intro hd
  obtain ⟨x,y,hxy⟩ := h
  rw [hd,mul_zero,add_zero] at hxy
  obtain ⟨a,ha⟩ := trace_transport_basis_u E
  let w : Fin 3 → k[X] := fun _ => 1
  let z := (x * e) * a.symm w
  have hz : a.symm (fun i => X * a z i) = a.symm w := by
    rw [trace_transport_basis_u_mul E a ha,a.symm_apply_apply]
    change traceFrobY E * ((x * e) * a.symm w) = _
    calc
      _ = (x * (traceFrobY E * e)) * a.symm w := by ring
      _ = _ := by rw [hxy,one_mul]
  have he := congrFun (a.symm.injective hz) 0
  change X * a z 0 = 1 at he
  have eq := congrArg (Polynomial.eval (0:k)) he
  simp at eq
#print axioms transport_reference_nonzero_d
end Q484.Crystal
