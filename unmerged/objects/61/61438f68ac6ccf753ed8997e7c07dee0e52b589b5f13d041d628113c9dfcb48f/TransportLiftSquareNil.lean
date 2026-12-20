import Q484.Crystal.TraceTransportScalarSpec
namespace Q484.Crystal
open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]

theorem transport_lift_coprime (f : R →+* S) (sur : Function.Surjective f)
    (nil : ∀ z, f z = 0 → IsNilpotent z) (a b : R) (h : IsCoprime (f a) (f b)) :
    IsCoprime a b := by
  obtain ⟨s,t,e⟩ := h
  obtain ⟨x,rfl⟩ := sur s
  obtain ⟨y,rfl⟩ := sur t
  have n := nil (x*a+y*b-1) (by rw [map_sub,map_one,map_add,map_mul,map_mul,e,sub_self])
  have unit := n.isUnit_add_left_of_commute isUnit_one (Commute.all _ _)
  have hu : IsUnit (x*a+y*b) := by convert unit using 1; ring
  obtain ⟨z,hz⟩ := hu.exists_left_inv
  exact ⟨z*x,z*y,by rw [mul_assoc,mul_assoc,← mul_add,hz]⟩

theorem transport_lift_poly_nil (f : R →+* S) (nil : ∀ z, f z = 0 → IsNilpotent z)
    (P : R[X]) (h : P.map f = 0) : IsNilpotent P := by
  change P ∈ nilradical R[X]
  have hc (i : ℕ) : IsNilpotent (P.coeff i) := nil _ (by rw [← coeff_map,h,coeff_zero])
  conv_lhs => rw [← P.as_sum_support_C_mul_X_pow]
  exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (show C (P.coeff i) ∈ nilradical R[X] from (hc i).map C))

theorem transport_lift_root_nil (f : R →+* S) (sur : Function.Surjective f)
    (nil : ∀ z, f z = 0 → IsNilpotent z) (F : R[X]) (G : S[X]) (eq : F.map f = G)
    (u : AdjoinRoot F →+* AdjoinRoot G)
    (hc : ∀ a, u (AdjoinRoot.of F a) = AdjoinRoot.of G (f a))
    (hx : u (AdjoinRoot.root F) = AdjoinRoot.root G) :
    Function.Surjective u ∧ ∀ z, u z = 0 → IsNilpotent z := by
  have mk (P : R[X]) : u (AdjoinRoot.mk F P) = AdjoinRoot.mk G (P.map f) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.map_add, map_add]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, AdjoinRoot.mk_X,
        map_mul, map_pow, hx, map_mul, map_pow, AdjoinRoot.mk_X]
      exact congrArg (fun b => b * AdjoinRoot.root G ^ n) (hc a)
  constructor
  · intro z
    induction z using AdjoinRoot.induction_on with
    | ih P =>
      obtain ⟨p,rfl⟩ := Polynomial.map_surjective _ sur P
      exact ⟨_,mk p⟩
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih P =>
    intro hz
    rw [mk] at hz
    obtain ⟨a,ha⟩ := AdjoinRoot.mk_eq_zero.mp hz
    obtain ⟨b,rfl⟩ := Polynomial.map_surjective _ sur a
    have hn := transport_lift_poly_nil f nil (P-F*b) (by rw [Polynomial.map_sub,Polynomial.map_mul,eq,ha,sub_self])
    have h := hn.map (AdjoinRoot.mk F)
    rwa [map_sub,map_mul,AdjoinRoot.mk_self,zero_mul,sub_zero] at h
end Q484.Crystal
