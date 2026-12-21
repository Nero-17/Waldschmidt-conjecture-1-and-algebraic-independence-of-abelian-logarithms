import Mathlib

namespace Q484.Signed

/-- Changing a rational quasi-isogeny by a nonzero rational factor preserves
the image of each rational Mordell--Weil subspace. -/
theorem cm_isogeny_subspace {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℚ V] [Module ℚ W] (f g : V →ₗ[ℚ] W)
    {r : ℚ} (hr : r ≠ 0) (he : ∀ v, g v = r • f v)
    (U : Submodule ℚ V) : U.map f = U.map g := by
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨r⁻¹ • v, U.smul_mem _ hv, ?_⟩
    rw [he, map_smul, smul_smul, mul_inv_cancel₀ hr, one_smul]
  · rintro ⟨v,hv,rfl⟩
    exact ⟨r • v, U.smul_mem _ hv, (map_smul f r v).trans (he v).symm⟩

/-- In a quadratic CM basis the anti-invariant coefficient of an invariant
quasi-endomorphism vanishes. -/
theorem cm_fixed_quasi_subspace {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℚ V] [Module ℚ W] (f g t : V →ₗ[ℚ] W)
    (a b : ℚ) (hg : g ≠ 0)
    (expand : ∀ v, g v = a • f v + b • t v)
    (conjugate : ∀ v, g v = a • f v - b • t v)
    (U : Submodule ℚ V) : U.map f = U.map g := by
  have eq (v : V) : g v = a • f v := by
    have h := (expand v).symm.trans (conjugate v)
    have h' : b • t v = -(b • t v) := by
      rw [sub_eq_add_neg] at h
      exact add_left_cancel h
    have hz : (2 : ℚ) • (b • t v) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h'
    have hb := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    simpa only [hb, add_zero] using expand v
  have ha : a ≠ 0 := by
    intro h
    apply hg
    ext v
    simpa [h] using eq v
  exact cm_isogeny_subspace f g ha eq U

end Q484.Signed


#print axioms Q484.Signed.cm_isogeny_subspace

#print axioms Q484.Signed.cm_fixed_quasi_subspace
