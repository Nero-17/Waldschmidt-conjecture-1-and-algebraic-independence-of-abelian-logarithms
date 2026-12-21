import Q484.Crystal.TracePeriodPair
import Q484.MixedSlots.ThreeShiftVelu
import Q484.Crystal.TracePeriodPrimitive
namespace Q484.MixedSlots
open Q484.Crystal
open scoped PeriodPair
set_option maxHeartbeats 1800000

theorem threeShiftVeluQuasi {I : Type*} [Fintype I] (L L' : PeriodPair) (r : I → ℂ)
    (e : (I × L.lattice) ≃ L'.lattice) (he : ∀ i w, (e (i,w)).val = w.val - r i)
    (avoid : ∀ z ∉ L'.lattice, ∀ i, z + r i ∉ L.lattice)
    (lam η₀ η₁ : ℂ) (hl : lam ∈ L'.lattice)
    (shift : ∀ z ∉ L.lattice, tracePeriodZeta L (z+lam) = tracePeriodZeta L z + η₀)
    (shift' : ∀ z ∉ L'.lattice, tracePeriodZeta L' (z+lam) = tracePeriodZeta L' z + η₁) :
    η₁ = (∑ i, ℘[L] (r i))*lam + Fintype.card I * η₀ := by
  let C := ∑ i, ℘[L] (r i)
  let f := fun z => tracePeriodZeta L' z - (∑ i, tracePeriodZeta L (z+r i)) - C*z
  have hd (z : ℂ) (hz : z ∉ L'.lattice) : HasDerivAt f 0 z := by
    have hs : HasDerivAt (fun t => ∑ i, tracePeriodZeta L (t+r i))
        (∑ i, -℘[L] (z+r i)) z := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have h := (trace_period_zeta_deriv L _ (avoid z hz i)).comp z
        ((hasDerivAt_id' z).add_const (r i))
      rw [mul_one] at h
      exact h
    have h := ((trace_period_zeta_deriv L' z hz).sub hs).sub ((hasDerivAt_id' z).const_mul C)
    have eq : -℘[L'] z - (∑ i, -℘[L] (z+r i)) - C*1 = 0 := by
      rw [(threeShiftVeluSum L L' r e he z).1,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
      unfold C
      ring
    rw [eq] at h
    exact h
  let b := L'.ω₁/2
  have hb : b ∉ L'.lattice := L'.ω₁_div_two_notMem_lattice
  have hbl : b+lam ∉ L'.lattice := fun h => hb (by simpa using L'.lattice.sub_mem h hl)
  have eq := L'.isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero
    (trace_period_connected L') (f := f)
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun {v} hv => (hd v hv).deriv) (x := b+lam) (y := b) hbl hb
  have step (i : I) : tracePeriodZeta L (b+lam+r i) = tracePeriodZeta L (b+r i) + η₀ := by
    rw [add_right_comm,shift _ (avoid b hb i)]
  unfold f at eq
  simp only [shift' b hb,step,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at eq
  change η₁ = C*lam + Fintype.card I * η₀
  linear_combination eq

#print axioms threeShiftVeluQuasi
end Q484.MixedSlots
