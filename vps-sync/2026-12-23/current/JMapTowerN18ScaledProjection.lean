import Mathlib

namespace Q484.Height

variable {I E D : Type*} [AddCommGroup E] [AddCommGroup D]

/-- Pointwise descent through the restriction of the dual polarization.
Geometric input to be supplied separately: the restriction is an isogeny
and the descended homomorphism is algebraic. -/
theorem n18_scaled_projection (H : AddSubgroup (I → E))
    (polar : (I → E) →+ D)
    (onto : Function.Surjective (polar.comp H.subtype))
    [Finite (polar.comp H.subtype).ker] :
    ∃ (R : (I → E) →+ (I → E)) (d : ℤ), d ≠ 0 ∧
      (∀ x, R x ∈ H) ∧ (∀ x ∈ H, R x = d • x) ∧
      (∀ x, polar (R x) = d • polar x) ∧ (∀ x, R (R x) = d • R x) := by
  classical
  let f := polar.comp H.subtype
  letI : Fintype f.ker := Fintype.ofFinite _
  let n := Fintype.card f.ker
  have hn : 0 < n := Fintype.card_pos
  have agree (x y : H) (h : f x = f y) : n • x = n • y := by
    have hm : x - y ∈ f.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, h, sub_self]
    have hz := congrArg (fun z : f.ker => z.val)
      (show Fintype.card f.ker • (⟨x-y,hm⟩ : f.ker) = 0 from card_nsmul_eq_zero)
    change n • (x-y) = (0 : H) at hz
    rwa [smul_sub, sub_eq_zero] at hz
  choose u hu using (show Function.Surjective f from onto)
  let lift : D →+ H :=
    { toFun := fun y => n • u y
      map_zero' := by
        have h := agree (u 0) 0 (by rw [hu, map_zero])
        simpa using h
      map_add' := by
        intro x y
        rw [← smul_add]
        apply agree
        rw [hu, map_add, hu, hu] }
  let R := H.subtype.comp (lift.comp polar)
  have image (x : I → E) : R x ∈ H := (lift (polar x)).property
  have fixed (x : I → E) (hx : x ∈ H) : R x = (n : ℤ) • x := by
    rw [natCast_zsmul]
    have a := agree (u (polar x)) ⟨x,hx⟩ (hu (polar x))
    exact congrArg (fun z : H => z.val) a
  refine ⟨R, n, by exact_mod_cast hn.ne', image, fixed, ?_, fun x => fixed _ (image x)⟩
  intro x
  rw [natCast_zsmul]
  change f (n • u (polar x)) = _
  rw [map_nsmul, hu]

#print axioms n18_scaled_projection
end Q484.Height
