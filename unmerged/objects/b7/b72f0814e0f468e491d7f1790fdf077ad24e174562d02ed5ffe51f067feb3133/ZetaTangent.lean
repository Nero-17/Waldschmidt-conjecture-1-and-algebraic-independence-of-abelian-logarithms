import Mathlib

namespace Q484.HeightDisk
open Filter Topology

theorem zetaTangent {K : Type*} [NontriviallyNormedField K] [CharZero K]
    (L X Y : K → K) (q D H : K)
    (hl : ContinuousAt L q) (hl₂ : ContinuousAt L (q+q))
    (hx : HasDerivAt X D q) (hy : HasDerivAt Y H q) (hd : D ≠ 0)
    (ha : ∀ᶠ r in 𝓝[≠] q, L (q+r) = L q + L r + (Y q-Y r)/(2*(X q-X r))) :
    L (q+q) = L q + L q + H/(2*D) := by
  have ht : Tendsto (fun r => L (q+r)) (𝓝[≠] q) (𝓝 (L (q+q))) :=
    hl₂.tendsto.comp (tendsto_const_nhds.add nhdsWithin_le_nhds)
  have tx := hasDerivAt_iff_tendsto_slope.mp hx
  have ty := hasDerivAt_iff_tendsto_slope.mp hy
  have tl : Tendsto (fun r => L q + L r) (𝓝[≠] q) (𝓝 (L q + L q)) :=
    tendsto_const_nhds.add (hl.tendsto.mono_left nhdsWithin_le_nhds)
  have tr := tl.add (ty.div (tendsto_const_nhds.mul tx) (mul_ne_zero (two_ne_zero : (2:K) ≠ 0) hd))
  apply tendsto_nhds_unique ht
  refine tr.congr' ?_
  filter_upwards [ha, self_mem_nhdsWithin, tx.eventually_ne hd] with r hr hne hs
  have h : r - q ≠ 0 := sub_ne_zero.mpr (show r ≠ q from hne)
  have he : X r - X q ≠ 0 := by
    intro e
    exact hs (by simp [slope_def_field,e])
  change L q + L r + slope Y q r / (2 * slope X q r) = L (q+r)
  rw [hr,slope_def_field,slope_def_field]
  rw [← neg_sub (Y r) (Y q), ← neg_sub (X r) (X q)]
  congr 1
  field_simp <;> ring

#print axioms zetaTangent
end Q484.HeightDisk
