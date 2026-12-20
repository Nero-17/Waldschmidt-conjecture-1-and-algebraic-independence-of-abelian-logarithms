import Mathlib
namespace Q484.Crystal
open Polynomial Algebra
variable {p : ℕ} [Fact p.Prime] {B k : Type*} [CommRing B] [Algebra ℤ_[p] B]
    [Field k] [CharP k p] [Algebra (ZMod p) k]
set_option maxHeartbeats 1300000

theorem transport_poly_p_dvd (P : ℤ_[p][X]) (h : P.map PadicInt.toZMod = 0) :
    C (p:ℤ_[p]) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  intro n
  rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,
    RingHom.mem_ker,← coeff_map,h,coeff_zero]

theorem transport_unramified_kernel (x : B) (a : k) (F : ℤ_[p][X])
    (hF : F.map PadicInt.toZMod = minpoly (ZMod p) a)
    (hx : aeval x F = 0)
    (P : ℤ_[p][X]) (h : aeval a (P.map PadicInt.toZMod) = 0) :
    ∃ Q : ℤ_[p][X], aeval x P = (p:B) * aeval x Q := by
  obtain ⟨q,hq⟩ := minpoly.dvd (ZMod p) a h
  obtain ⟨Q,rfl⟩ := Polynomial.map_surjective PadicInt.toZMod (fun z => ⟨(z.val:ℤ_[p]), by rw [map_natCast,ZMod.natCast_zmod_val]⟩) q
  obtain ⟨T,hT⟩ := transport_poly_p_dvd (P-F*Q) (by
    rw [Polynomial.map_sub,Polynomial.map_mul,hF,hq,sub_self])
  refine ⟨T,?_⟩
  have he := congrArg (aeval x) hT
  rw [map_sub,map_mul,hx,zero_mul,sub_zero,map_mul,aeval_C,map_natCast] at he
  exact he
#print axioms transport_unramified_kernel
end Q484.Crystal

