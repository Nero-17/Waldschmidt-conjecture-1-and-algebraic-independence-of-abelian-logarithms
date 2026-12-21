import Mathlib

namespace Q484.Curve
variable {k R S K : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing K]
  [Algebra k R] [Algebra k S] [Algebra k K]

theorem origin_fiber_iff (φ : R →ₐ[k] S) (o : R →ₐ[k] k) (f : S →ₐ[k] K) :
    Ideal.map φ.toRingHom (RingHom.ker o.toRingHom) ≤ RingHom.ker f.toRingHom ↔
      f.comp φ = (Algebra.ofId k K).comp o := by
  rw [Ideal.map_le_iff_le_comap]
  constructor
  · intro h
    apply AlgHom.ext
    intro x
    have hx : x - algebraMap k R (o x) ∈ RingHom.ker o.toRingHom := by
      change o (x - algebraMap k R (o x)) = 0
      rw [map_sub, o.commutes]
      simp
    have hz : f (φ (x - algebraMap k R (o x))) = 0 := h hx
    rw [map_sub, φ.commutes, map_sub, f.commutes, sub_eq_zero] at hz
    exact hz
  · intro h x hx
    change f (φ x) = 0
    change o x = 0 at hx
    have he := DFunLike.congr_fun h x
    change f (φ x) = algebraMap k K (o x) at he
    rw [he, hx, map_zero]

noncomputable def origin_fiber_points (φ : R →ₐ[k] S) (o : R →ₐ[k] k) :
    {f : S →ₐ[k] K // f.comp φ = (Algebra.ofId k K).comp o} ≃
      ((S ⧸ Ideal.map φ.toRingHom (RingHom.ker o.toRingHom)) →ₐ[k] K) where
  toFun f := Ideal.Quotient.liftₐ _ f.val (by
    intro x hx
    exact (origin_fiber_iff φ o f.val).mpr f.property hx)
  invFun g := ⟨g.comp (Ideal.Quotient.mkₐ k _), by
    apply (origin_fiber_iff φ o _).mp
    intro x hx
    change g (Ideal.Quotient.mk _ x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]⟩
  left_inv f := by
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    rfl
  right_inv g := by
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

noncomputable def two_kernel_chart {G : Type*} [AddCommGroup G]
    (φ : R →ₐ[k] S) (o : R →ₐ[k] k) (chart : (S →ₐ[k] K) → G)
    (hinj : Function.Injective chart)
    (heq : ∀ f : S →ₐ[k] K, f.comp φ = (Algebra.ofId k K).comp o ↔ (2 : ℕ) • chart f = 0)
    (hcover : ∀ x : G, (2 : ℕ) • x = 0 → ∃ f, chart f = x) :
    {x : G // (2 : ℕ) • x = 0} ≃
      ((S ⧸ Ideal.map φ.toRingHom (RingHom.ker o.toRingHom)) →ₐ[k] K) := by
  let e : {f : S →ₐ[k] K // f.comp φ = (Algebra.ofId k K).comp o} →
      {x : G // (2 : ℕ) • x = 0} := fun f => ⟨chart f.val, (heq f.val).mp f.property⟩
  have hb : Function.Bijective e := by
    constructor
    · intro a b h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    · intro x
      obtain ⟨a, ha⟩ := hcover x.val x.property
      refine ⟨⟨a, (heq a).mpr ?_⟩, Subtype.ext ha⟩
      rw [ha]
      exact x.property
  exact (Equiv.ofBijective e hb).symm.trans (origin_fiber_points φ o)
end Q484.Curve
