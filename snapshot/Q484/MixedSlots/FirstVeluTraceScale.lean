import Q484.MixedSlots.ThreeShiftVelu

namespace Q484.MixedSlots
open scoped PeriodPair
open Finset
set_option maxHeartbeats 1400000

theorem firstVeluTraceScale {I : Type*} [Fintype I] [Zero I] [DecidableEq I]
    (L T : PeriodPair) (a : ℂ) (r : I → ℂ)
    (e : (I × L.lattice) ≃ T.lattice)
    (he : ∀ i w, (e (i,w)).val = a * (w.val - r i))
    (h0 : r 0 ∈ L.lattice) (z : ℂ) :
    ℘[T] (a*z) = ((∑ i, ℘[L] (z+r i)) -
      ∑ i ∈ univ.erase 0, ℘[L] (r i)) / a^2 := by
  have hz : ℘[L] (r 0) = 0 := L.weierstrassP_coe ⟨_,h0⟩
  have hh := sum_erase_add univ (fun i => ℘[L] (r i)) (mem_univ 0)
  rw [hz, add_zero] at hh
  rw [hh, ← sum_sub_distrib, Finset.sum_div]
  have hs := e.hasSum_iff.mpr (T.hasSum_weierstrassP (a*z))
  refine HasSum.unique ?_ (hasSum_fintype _)
  apply hs.prod_fiberwise
  intro i
  have h := (L.hasSum_weierstrassP (z+r i)).sub (L.hasSum_weierstrassP (r i))
  refine (h.div_const (a^2)).congr_fun ?_
  intro w
  simp only [Function.comp_apply, he,
    show a*z-a*(w.val-r i) = a*(z+r i-w.val) by ring,
    mul_pow, show (w.val-r i)^2 = (r i-w.val)^2 by ring,
    div_eq_mul_inv, mul_inv_rev]
  ring

theorem firstVeluTraceScaleX {K D : Type*} [Field K] [AddCommGroup D]
    (j : K →+* ℂ) (x : D → K) (H : AddSubgroup D) [Fintype H] [DecidableEq H]
    (L T : PeriodPair) (a a₂ : ℂ) (r : H → ℂ)
    (e : (H × L.lattice) ≃ T.lattice)
    (he : ∀ i w, (e (i,w)).val = a * (w.val - r i))
    (h0 : r 0 ∈ L.lattice) (P : D) (z : ℂ)
    (tr : ∀ h : H, j (x (P + h.val)) = ℘[L] (z+r h) - a₂/3)
    (atKer : ∀ h : H, h ≠ 0 → j (x h.val) = ℘[L] (r h) - a₂/3) :
    ℘[T] (a*z) =
      (j ((∑ h : H, x (P+h.val)) - ∑ h ∈ univ.erase (0:H), x h.val) + a₂/3) / a^2 := by
  rw [firstVeluTraceScale L T a r e he h0 z, map_sub, map_sum, map_sum]
  have hk : (∑ h ∈ univ.erase (0:H), j (x h.val)) =
      ∑ h ∈ univ.erase (0:H), (℘[L] (r h) - a₂/3) :=
    sum_congr rfl fun h hh => atKer h (mem_erase.mp hh).1
  rw [hk]
  simp only [tr, sum_sub_distrib]
  have hc := sum_erase_add univ (fun _ : H => a₂/3) (mem_univ 0)
  rw [← hc]
  ring

#print axioms firstVeluTraceScale
#print axioms firstVeluTraceScaleX
end Q484.MixedSlots
