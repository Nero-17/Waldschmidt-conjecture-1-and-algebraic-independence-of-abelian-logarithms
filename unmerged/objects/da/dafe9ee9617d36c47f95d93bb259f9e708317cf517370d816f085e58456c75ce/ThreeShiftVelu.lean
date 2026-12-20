import Mathlib
namespace Q484.MixedSlots
open scoped PeriodPair
open Finset
noncomputable section

variable {I : Type*} [Fintype I] (L L' : PeriodPair) (r : I → ℂ)
    (e : (I × L.lattice) ≃ L'.lattice)
    (he : ∀ i w, (e (i,w)).val = w.val - r i)

include he in
theorem threeShiftVeluSum (z : ℂ) :
    ℘[L'] z = ∑ i, (℘[L] (z + r i) - ℘[L] (r i)) ∧
    ℘'[L'] z = ∑ i, ℘'[L] (z + r i) := by
  constructor
  · have hs := e.hasSum_iff.mpr (L'.hasSum_weierstrassP z)
    refine HasSum.unique ?_ (hasSum_fintype _)
    apply hs.prod_fiberwise
    intro i
    have h := (L.hasSum_weierstrassP (z+r i)).sub (L.hasSum_weierstrassP (r i))
    refine h.congr_fun ?_
    intro w
    simp only [Function.comp_apply,he,show z - (w.val-r i) = z+r i-w.val by ring,
      show (w.val-r i)^2 = (r i-w.val)^2 by ring]
    ring
  · have hs := e.hasSum_iff.mpr (L'.hasSum_derivWeierstrassP z)
    refine HasSum.unique ?_ (hasSum_fintype _)
    apply hs.prod_fiberwise
    intro i
    refine (L.hasSum_derivWeierstrassP (z+r i)).congr_fun ?_
    intro w
    simp only [Function.comp_apply,he,show z - (w.val-r i) = z+r i-w.val by ring]

include he in
theorem threeShiftVelu [Zero I] [DecidableEq I] (h0 : r 0 ∈ L.lattice) (a₂ z : ℂ) :
    ℘[L'] z - a₂/3 = (∑ i, (℘[L] (z+r i) - a₂/3)) -
      ∑ i ∈ univ.erase 0, (℘[L] (r i) - a₂/3) ∧
    ℘'[L'] z / 2 = ∑ i, ℘'[L] (z+r i) / 2 := by
  obtain ⟨hx,hy⟩ := threeShiftVeluSum L L' r e he z
  have hz : ℘[L] (r 0) = 0 := L.weierstrassP_coe ⟨_,h0⟩
  constructor
  · have h := sum_erase_add univ (fun i => ℘[L] (r i) - a₂/3) (mem_univ 0)
    rw [hz] at h
    rw [hx,eq_sub_of_add_eq h]
    simp only [sum_sub_distrib]
    ring
  · rw [hy,Finset.sum_div]

#print axioms threeShiftVelu
end
end Q484.MixedSlots
