import Q484.MixedSlots.FirstVeluTraceScale

namespace Q484.MixedSlots
open scoped PeriodPair
open Finset

theorem firstVeluTraceLong {K D : Type*} [Field K] [AddCommGroup D]
    (j : K →+* ℂ) (x : D → K) (H : AddSubgroup D) [Fintype H] [DecidableEq H]
    (L T : PeriodPair) (a a₂ targetA₂ : ℂ) (r : H → ℂ)
    (e : (H × L.lattice) ≃ T.lattice)
    (he : ∀ i w, (e (i,w)).val = a * (w.val - r i))
    (h0 : r 0 ∈ L.lattice) (P : D) (z : ℂ)
    (tr : ∀ h : H, j (x (P + h.val)) = ℘[L] (z+r h) - a₂/3)
    (atKer : ∀ h : H, h ≠ 0 → j (x h.val) = ℘[L] (r h) - a₂/3)
    (targetX : K) (chart : j targetX = ℘[T] (a*z) - targetA₂/3) :
    let X := (∑ h : H, x (P+h.val)) - ∑ h ∈ univ.erase (0:H), x h.val
    (∑ h ∈ univ.erase (0:H), ℘[L] (r h)) =
      j (∑ h ∈ univ.erase (0:H), x h.val) + ((Fintype.card H : ℂ) - 1) * a₂/3 ∧
    j targetX = j X / a^2 + (a₂ / a^2 - targetA₂)/3 ∧
    (targetA₂ = a₂ / a^2 → j targetX = j X / a^2) := by
  intro X
  have ht : j targetX = j X / a^2 + (a₂ / a^2 - targetA₂)/3 := by
    rw [chart, firstVeluTraceScaleX j x H L T a a₂ r e he h0 P z tr atKer]
    unfold X
    ring
  refine ⟨?_, ht, fun ha => by rw [ht, ha]; ring⟩
  rw [map_sum]
  have hk : (∑ h ∈ univ.erase (0:H), j (x h.val)) =
      ∑ h ∈ univ.erase (0:H), (℘[L] (r h) - a₂/3) :=
    sum_congr rfl fun h hh => atKer h (mem_erase.mp hh).1
  have hc := sum_erase_add univ (fun _ : H => a₂/3) (mem_univ 0)
  have hu : (∑ _h : H, a₂/3) = (Fintype.card H : ℂ) * (a₂/3) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
  rw [hu] at hc
  rw [hk, sum_sub_distrib]
  linear_combination hc

#print axioms firstVeluTraceLong
end Q484.MixedSlots
