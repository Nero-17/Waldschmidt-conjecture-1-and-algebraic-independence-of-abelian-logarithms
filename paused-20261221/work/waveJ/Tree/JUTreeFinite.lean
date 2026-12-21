import Mathlib
namespace Q484.Curve
variable {k R S : Type*} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
variable (φ : R →ₐ[k] S) (o : R →ₐ[k] k) [Module.Finite R S]

theorem treeFiberFinite (hφ : ∀ r, algebraMap R S r = φ r) :
    Module.Finite k (S ⧸ Ideal.map φ.toRingHom (RingHom.ker o.toRingHom)) := by
  classical
  let I := Ideal.map φ.toRingHom (RingHom.ker o.toRingHom)
  let q := Ideal.Quotient.mkₐ k I
  have he (r : R) : q (φ r) = algebraMap k (S ⧸ I) (o r) := by
    have hr : r - algebraMap k R (o r) ∈ RingHom.ker o.toRingHom := by
      change o (r - algebraMap k R (o r)) = 0
      rw [map_sub, o.commutes]
      simp
    have hz : q (φ (r - algebraMap k R (o r))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φ.toRingHom hr)
    rw [map_sub, φ.commutes, map_sub, q.commutes, sub_eq_zero] at hz
    exact hz
  obtain ⟨⟨t, ht⟩⟩ := (inferInstance : Module.Finite R S)
  refine ⟨⟨t.image q, top_unique ?_⟩⟩
  intro x hx
  clear hx
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hs : s ∈ Submodule.span R (↑t : Set S) := by simp [ht]
  change q s ∈ Submodule.span k (↑(t.image q) : Set (S ⧸ I))
  induction hs using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [Algebra.smul_def, hφ, map_mul, he, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ ha

theorem treeFiberFiniteDimensional (hφ : ∀ r, algebraMap R S r = φ r) :
    FiniteDimensional k (S ⧸ Ideal.map φ.toRingHom (RingHom.ker o.toRingHom)) :=
  treeFiberFinite φ o hφ
end Q484.Curve
