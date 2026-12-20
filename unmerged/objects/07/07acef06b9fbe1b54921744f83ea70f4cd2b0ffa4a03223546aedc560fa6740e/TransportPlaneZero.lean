import Q484.CrystalFull.TransportPlanePolynomial
namespace Q484.Crystal
open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]

theorem transport_plane_zero (f : R →+* S) (sur : Function.Surjective f)
    (F : R[X][X]) (G : S[X][X]) (eq : F.map (mapRingHom f) = G)
    (u : AdjoinRoot F →+* AdjoinRoot G)
    (hc : ∀ a, u (AdjoinRoot.of F a) = AdjoinRoot.of G (a.map f))
    (hx : u (AdjoinRoot.root F) = AdjoinRoot.root G)
    (z : AdjoinRoot F) (hz : u z = 0) :
    ∃ p : MvPolynomial (Fin 2) R, MvPolynomial.eval₂ (algebraMap R (AdjoinRoot F))
      ![AdjoinRoot.of F X,AdjoinRoot.root F] p = z ∧ MvPolynomial.map f p = 0 := by
  have mk (P : R[X][X]) : u (AdjoinRoot.mk F P) = AdjoinRoot.mk G (P.map (mapRingHom f)) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.map_add, map_add]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, AdjoinRoot.mk_X,
        map_mul, map_pow, hx, map_mul, map_pow, AdjoinRoot.mk_X]
      exact congrArg (fun b => b * AdjoinRoot.root G ^ n) (hc a)
  obtain ⟨P,hP,hz'⟩ : ∃ P : R[X][X], P.map (mapRingHom f) = 0 ∧ AdjoinRoot.mk F P = z := by
    induction z using AdjoinRoot.induction_on with
    | ih P =>
      rw [mk] at hz
      obtain ⟨a,ha⟩ := AdjoinRoot.mk_eq_zero.mp hz
      have sm : Function.Surjective (mapRingHom f) := Polynomial.map_surjective _ sur
      obtain ⟨b,rfl⟩ := Polynomial.map_surjective _ sm a
      exact ⟨P-F*b,by rw [Polynomial.map_sub,Polynomial.map_mul,eq,ha,sub_self],
        by rw [map_sub,map_mul,AdjoinRoot.mk_self,zero_mul,sub_zero]⟩
  let e := MvPolynomial.eval₂Hom (algebraMap R (AdjoinRoot F))
    ![AdjoinRoot.of F X,AdjoinRoot.root F]
  let q (a : R[X]) : MvPolynomial (Fin 2) R :=
    ∑ i ∈ a.support, MvPolynomial.C (a.coeff i) * MvPolynomial.X 0 ^ i
  have x : e (MvPolynomial.X 0) = AdjoinRoot.of F X := by simp [e]
  have y : e (MvPolynomial.X 1) = AdjoinRoot.root F := by simp [e]
  have ec (r : R) : e (MvPolynomial.C r) = AdjoinRoot.of F (C r) := by
    change e _ = algebraMap R (AdjoinRoot F) r
    simp [e]
  have hq (a : R[X]) : e (q a) = AdjoinRoot.of F a := by
    simp only [q,map_sum,map_mul,map_pow,x,ec]
    conv => rhs; rw [a.as_sum_support_C_mul_X_pow]
    simp only [map_sum,map_mul,map_pow]
  refine ⟨∑ j ∈ P.support, q (P.coeff j) * MvPolynomial.X 1 ^ j,?_,?_⟩
  · change e _ = z
    rw [← hz']
    simp only [map_sum,map_mul,map_pow,hq,y]
    conv => rhs; rw [P.as_sum_support_C_mul_X_pow]
    simp only [map_sum,map_mul,map_pow,AdjoinRoot.mk_X]
    rfl
  · rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_mul,show MvPolynomial.map f (q (P.coeff j)) = 0 from ?_,zero_mul]
    unfold q
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h : (P.coeff j).map f = 0 := by
      change mapRingHom f _ = 0
      rw [← coeff_map,hP,coeff_zero]
    rw [map_mul,MvPolynomial.map_C,← coeff_map,h,coeff_zero,map_zero,zero_mul]

end Q484.Crystal
