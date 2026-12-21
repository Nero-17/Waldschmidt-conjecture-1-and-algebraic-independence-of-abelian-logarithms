import Q484.Crystal.ExceptionDeuringRealInfSpecialN7

namespace Q484.Crystal.NeroFirstCopy

theorem firstDeuringRealInfTargetN7 {R V L : Type*}
    [CommRing R] [CommRing V] [Field L] [Algebra R V] [Algebra R L]
    (W Z : WeierstrassCurve.Affine R)
    [Algebra (pdInfinityRing W) V] [IsScalarTower R (pdInfinityRing W) V]
    (B : pdInfinityRing W) [IsLocalization.Away B V]
    (b : pdInfinityRing Z →ₐ[R] V) (s : V →+* L)
    (source : ∀ a : pdInfinityRing W, ∃ p : MvPolynomial (Fin 2) R,
      MvPolynomial.eval₂Hom (algebraMap R (pdInfinityRing W))
        ![traceFrobT W,traceFrobZ W] p = a ∧
      s (algebraMap (pdInfinityRing W) V a) =
        MvPolynomial.eval₂Hom (algebraMap R L) ![(0 : L),0] p)
    (hz : s (b (traceFrobZ Z)) = 0) :
    s (b (traceFrobT Z)) = 0 ∧
    ∃ t : pdInfinityRing Z →ₐ[R] L,
      t (traceFrobT Z) = 0 ∧ t (traceFrobZ Z) = 0 ∧ ∀ a, s (b a) = t a := by
  obtain ⟨r,rt,rz⟩ := trace_infinity_point W (0 : L) 0 (pdInfinity_origin W).1
  have sr (a : pdInfinityRing W) : s (algebraMap (pdInfinityRing W) V a) = r a := by
    obtain ⟨p,ha,hp⟩ := source a
    rw [hp,← ha]
    exact (firstDeuringRealInfinityPairN7 (algebraMap R (pdInfinityRing W))
      (algebraMap R L) r.toRingHom (RingHom.id L) (traceFrobT W) (traceFrobZ W)
      0 0 (fun c => r.commutes c) rt rz p).symm
  have sc (c : R) : s (algebraMap R V c) = algebraMap R L c :=
    (congrArg s ((IsScalarTower.toAlgHom R (pdInfinityRing W) V).commutes c).symm).trans
      ((sr _).trans (r.commutes c))
  let u : V →ₐ[R] L := { s with commutes' := sc }
  let t := u.comp b
  have eq : pdInfinityEq Z (traceFrobT Z) (traceFrobZ Z) = 0 :=
    (trace_infinity_surj Z (AlgHom.id R (pdInfinityRing Z)) (fun x => ⟨x,rfl⟩)).2
  have zero : t (traceFrobZ Z) = 0 := hz
  have e := congrArg t eq
  simp only [pdInfinityEq, map_add, map_sub, map_mul, map_pow, map_zero,
    zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0),
    mul_zero, add_zero, sub_zero, zero_sub, neg_eq_zero] at e
  have ht : t (traceFrobT Z) = 0 := eq_zero_of_pow_eq_zero e
  exact ⟨ht,t,ht,zero,fun _ => rfl⟩

#print axioms firstDeuringRealInfTargetN7
end Q484.Crystal.NeroFirstCopy
