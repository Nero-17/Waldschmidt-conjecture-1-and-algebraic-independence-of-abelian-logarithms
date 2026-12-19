import Mathlib
namespace Q484.Crystal
open IsLocalRing Polynomial
variable {p : ℕ} [Fact p.Prime] {B k : Type} [CommRing B] [IsLocalRing B]
    [Algebra ℤ_[p] B] [Field k] [CharP k p] [Algebra (ZMod p) k]
set_option maxHeartbeats 1300000

theorem transport_unramified_coeff (i : k →+* ResidueField B) :
    (residue B).comp (algebraMap ℤ_[p] B) =
      (i.comp (algebraMap (ZMod p) k)).comp PadicInt.toZMod := by
  let f := (residue B).comp (algebraMap ℤ_[p] B)
  have hp : f (p:ℤ_[p]) = 0 := by
    rw [map_natCast]
    simpa only [map_natCast,map_zero] using congrArg i (CharP.cast_eq_zero k p)
  ext x
  let n := (PadicInt.toZMod x).val
  have hn : (n : ZMod p) = PadicInt.toZMod x := ZMod.natCast_zmod_val _
  have h : (n:ℤ_[p]) - x ∈ RingHom.ker PadicInt.toZMod := by
    rw [RingHom.mem_ker,map_sub,map_natCast,hn,sub_self]
  rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h
  obtain ⟨y,hy⟩ := h
  have he := congrArg f hy
  rw [map_sub,map_mul,hp,zero_mul,sub_eq_zero,map_natCast] at he
  change f x = i (algebraMap (ZMod p) k (PadicInt.toZMod x))
  rw [← he,← hn,map_natCast,map_natCast]

theorem transport_unramified_eval (i : k →+* ResidueField B)
    (a : k) (x : B) (hx : residue B x = i a) (P : ℤ_[p][X]) :
    residue B (aeval x P) = i (aeval a (P.map PadicInt.toZMod)) := by
  induction P using Polynomial.induction_on' with
  | add P Q h g => rw [map_add,Polynomial.map_add,map_add,map_add,map_add,h,g]
  | monomial n b =>
    have e := DFunLike.congr_fun (transport_unramified_coeff (p:=p) i) b
    simp only [RingHom.comp_apply] at e
    rw [← C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      map_mul,map_pow,aeval_C,aeval_X,hx,e]
#print axioms transport_unramified_eval
end Q484.Crystal
