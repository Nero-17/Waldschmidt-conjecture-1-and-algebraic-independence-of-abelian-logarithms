import Q484.Crystal.PDInfinityRing

namespace Q484.Crystal.NeroFirstCopy
variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]

set_option maxHeartbeats 2200000 in
theorem firstCMCubeLocMod (d : Derivation O A A) (I : Ideal A)
    (h3 : Ideal.Quotient.mk I (3 : A) = 0) (x y : A)
    (hx : Ideal.Quotient.mk I (d (d (d x))) = 0)
    (hy : Ideal.Quotient.mk I (d (d (d y))) = 0)
    (gen : ∀ z : A, ∃ t ∈ Algebra.adjoin O ({x,y} : Set A),
      IsUnit t ∧ z*t ∈ Algebra.adjoin O ({x,y} : Set A)) :
    ∀ z : A, Ideal.Quotient.mk I (d (d (d z))) = 0 := by
  let q := Ideal.Quotient.mk I
  have mul (a b : A) : q (d (d (d (a*b)))) =
      q a * q (d (d (d b))) + q b * q (d (d (d a))) := by
    have e : d (d (d (a*b))) = a*d (d (d b)) + b*d (d (d a)) +
        3*(d a*d (d b)+d b*d (d a)) := by
      simp only [Derivation.leibniz,smul_eq_mul,map_add]
      ring
    change q (3 : A) = 0 at h3
    rw [e,map_add,map_mul q (3 : A),h3,zero_mul,add_zero,map_add,map_mul,map_mul]
  have kill : ∀ z ∈ Algebra.adjoin O ({x,y} : Set A), q (d (d (d z))) = 0 := by
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro t ht
      rcases ht with rfl | ht
      · exact hx
      · obtain rfl : t = y := ht
        exact hy
    · intro r
      rw [Derivation.map_algebraMap,map_zero,map_zero,map_zero]
    · intro a b _ _ ha hb
      rw [map_add,map_add,map_add,map_add,ha,hb,add_zero]
    · intro a b _ _ ha hb
      rw [mul,ha,hb,mul_zero,mul_zero,add_zero]
  intro z
  obtain ⟨t,ht,hu,hzt⟩ := gen z
  have e := kill _ hzt
  rw [mul,kill _ ht,mul_zero,zero_add] at e
  exact (hu.map q).mul_left_cancel (e.trans (mul_zero (q t)).symm)

theorem firstCMShiftCubeLocN7 (d : Derivation O A A) (ζ : O)
    (hζ : ζ^2+ζ+1 = 0) (x y : A)
    (gen : ∀ z : A, ∃ t ∈ Algebra.adjoin O ({x,y} : Set A),
      IsUnit t ∧ z*t ∈ Algebra.adjoin O ({x,y} : Set A)) :
    let I := Ideal.span ({algebraMap O A (ζ-1)} : Set A)
    Ideal.Quotient.mk I (d (d (d x))) = 0 →
    Ideal.Quotient.mk I (d (d (d y))) = 0 →
    ∀ z : A, Ideal.Quotient.mk I (d (d (d z))) = 0 := by
  intro I hx hy
  have h3 : Ideal.Quotient.mk I (3 : A) = 0 := by
    have e : (3 : O) = (ζ-1)*(-(ζ+2)) := by linear_combination hζ
    apply (Ideal.Quotient.eq_zero_iff_mem).mpr
    have ea := congrArg (algebraMap O A) e
    rw [map_ofNat,map_mul] at ea
    rw [ea]
    exact Ideal.mul_mem_right _ I (Ideal.subset_span (Set.mem_singleton _))
  exact firstCMCubeLocMod d I h3 x y hx hy gen

#print axioms firstCMCubeLocMod
#print axioms firstCMShiftCubeLocN7
end Q484.Crystal.NeroFirstCopy
