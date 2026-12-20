import Mathlib

namespace Q484.Crystal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
variable {O M k : Type*} [CommRing O] [Field M] [Field k] [Algebra O M]
    (R : Subalgebra O M) (t : R) (x y u w : M)

def transportIntegralCover : Ideal R where
  carrier := {a | ∃ d e : R, d + t*e = a ∧ d.val*x ∈ R ∧ d.val*y ∈ R ∧ e.val*u ∈ R ∧ e.val*w ∈ R}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨d,e,rfl,hx,hy,hu,hw⟩ ⟨f,g,rfl,jx,jy,ju,jw⟩
    refine ⟨d+f,e+g,by ring,?_⟩
    simp only [Subalgebra.coe_add,add_mul]
    exact ⟨R.add_mem hx jx,R.add_mem hy jy,R.add_mem hu ju,R.add_mem hw jw⟩
  smul_mem' := by
    rintro a _ ⟨d,e,rfl,hx,hy,hu,hw⟩
    refine ⟨a*d,a*e,by rw [smul_eq_mul]; ring,?_⟩
    simp only [Subalgebra.coe_mul,mul_assoc]
    exact ⟨R.mul_mem a.property hx,R.mul_mem a.property hy,R.mul_mem a.property hu,
      R.mul_mem a.property hw⟩

theorem transport_integral_fiber [Algebra.FiniteType O R] [IsAlgClosed k] (ρ : O →+* k)
    (J : Ideal R) [J.IsMaximal] (le : transportIntegralCover R t x y u w ≤ J)
    (f : k →+* (R ⧸ J)) (hf : ∀ b : O, algebraMap O (R ⧸ J) b = f (ρ b))
    (special : ∀ v : R →+* k, (∀ a, v (algebraMap O R a) = ρ a) →
      (∃ d : R, v d ≠ 0 ∧ d.val*x ∈ R ∧ d.val*y ∈ R) ∨
      (v t ≠ 0 ∧ ∃ e : R, v e ≠ 0 ∧ e.val*u ∈ R ∧ e.val*w ∈ R)) : False := by
  let I := transportIntegralCover R t x y u w
  letI : Field (R ⧸ J) := Ideal.Quotient.field J
  letI : Algebra O k := ρ.toAlgebra
  letI : Algebra k (R ⧸ J) := f.toAlgebra
  letI : IsScalarTower O k (R ⧸ J) := IsScalarTower.of_algebraMap_eq hf
  letI : Algebra.FiniteType k (R ⧸ J) :=
    Algebra.FiniteType.of_restrictScalars_finiteType O k (R ⧸ J)
  letI : Module.Finite k (R ⧸ J) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ J)
  let g : (R ⧸ J) →ₐ[k] k := IsAlgClosed.lift
  let v := g.toRingHom.comp (Ideal.Quotient.mk J)
  have hv (b : O) : v (algebraMap O R b) = ρ b := by
    change g (algebraMap O (R ⧸ J) b) = _
    rw [hf]
    exact g.commutes _
  have hv0 (z : R) (hz : z ∈ I) : v z = 0 := by
    change g (Ideal.Quotient.mk J z) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (le hz),map_zero]
  rcases special v hv with ⟨d,hd,hx,hy⟩ | ⟨ht,e,he,hu,hw⟩
  · exact hd (hv0 d ⟨d,0,by simp,hx,hy,by simp,by simp⟩)
  · apply mul_ne_zero ht he
    rw [← map_mul]
    exact hv0 _ ⟨0,e,by simp,by simp,by simp,hu,hw⟩

theorem transport_integral_glue_points [Algebra.FiniteType O R]
    [IsDomain O] {K : Type*} [Field K] [IsAlgClosed K] [Algebra O K] [IsFractionRing O K]
    [IsAlgClosed k] (ρ : O →+* k) (sur : Function.Surjective ρ)
    (rank : ∀ a : O, a ≠ 0 → ∀ b : O, ρ b = 0 → ∃ n : ℕ, a ∣ b^n)
    (generic : ∀ v : R →+* K, (∀ a, v (algebraMap O R a) = algebraMap O K a) →
      (∃ d : R, v d ≠ 0 ∧ d.val*x ∈ R ∧ d.val*y ∈ R) ∨
      (v t ≠ 0 ∧ ∃ e : R, v e ≠ 0 ∧ e.val*u ∈ R ∧ e.val*w ∈ R))
    (special : ∀ v : R →+* k, (∀ a, v (algebraMap O R a) = ρ a) →
      (∃ d : R, v d ≠ 0 ∧ d.val*x ∈ R ∧ d.val*y ∈ R) ∨
      (v t ≠ 0 ∧ ∃ e : R, v e ≠ 0 ∧ e.val*u ∈ R ∧ e.val*w ∈ R)) :
    ∃ d e : R, d+t*e = 1 ∧ d.val*x ∈ R ∧ d.val*y ∈ R ∧ e.val*u ∈ R ∧ e.val*w ∈ R := by
  let I := transportIntegralCover R t x y u w
  change (1:R) ∈ I
  by_contra bad
  obtain ⟨J,hJ,le⟩ := Ideal.exists_le_maximal I (fun h => bad (by rw [h]; trivial))
  letI : J.IsMaximal := hJ
  letI : Field (R ⧸ J) := Ideal.Quotient.field J
  by_cases h : ∃ a : O, a ≠ 0 ∧ algebraMap O R a ∈ J
  · obtain ⟨a,ha,ga⟩ := h
    have hker : RingHom.ker ρ ≤ RingHom.ker (algebraMap O (R ⧸ J)) := by
      intro b hb
      obtain ⟨n,c,hc⟩ := rank a ha b hb
      have h : algebraMap O (R ⧸ J) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ga
      apply RingHom.mem_ker.mpr
      exact eq_zero_of_pow_eq_zero (n:=n) (by rw [← map_pow,hc,map_mul,h,zero_mul])
    letI : Algebra O k := ρ.toAlgebra
    let f := RingHom.liftOfSurjective ρ sur ⟨algebraMap O (R ⧸ J),hker⟩
    letI : Algebra k (R ⧸ J) := f.toAlgebra
    have hf (b : O) : algebraMap O (R ⧸ J) b = f (ρ b) := by
      exact (RingHom.liftOfSurjective_comp_apply ρ sur ⟨algebraMap O (R ⧸ J),hker⟩ b).symm
    exact transport_integral_fiber R t x y u w ρ J le f hf special
  · have inj : Function.Injective (algebraMap O (R ⧸ J)) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro a ha
      by_contra hn
      exact h ⟨a,hn,Ideal.Quotient.eq_zero_iff_mem.mp ha⟩
    let f : K →+* R ⧸ J := IsFractionRing.lift inj
    exact transport_integral_fiber R t x y u w (algebraMap O K) J le f
      (fun b => (IsFractionRing.lift_algebraMap inj b).symm) generic

#print axioms transport_integral_glue_points
end Q484.Crystal
