import Q484.MixedSlots.ThreeShiftVelu
import Q484.MixedSlots.ThreeShiftVeluCurve

namespace Q484.CrystalFull
open Q484.MixedSlots
open scoped PeriodPair
set_option maxHeartbeats 1200000

theorem deuring72_velu_complex {K D G : Type} [Field K] [AddCommGroup D] [AddCommGroup G]
    (j : K →+* ℂ) (x y : D → K) (a₂ : ℂ)
    (L L' : PeriodPair) (exp : ℂ →+ G) (sur : Function.Surjective exp)
    (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (ι : D →+ G) (inj : Function.Injective ι)
    (coord : ∀ P : D, P ≠ 0 → ∀ z : ℂ, exp z = ι P →
      j (x P) = ℘[L] z - a₂/3 ∧ j (y P) = ℘'[L] z / 2)
    (H : AddSubgroup D) [Fintype H] [DecidableEq H]
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val)
    (e : H × L.lattice ≃ L'.lattice) (he : ∀ h w, (e (h,w)).val = w.val - r h) :
    let X := fun P : D => (∑ h : H, x (P+h.val)) - ∑ h ∈ Finset.univ.erase (0:H), x h.val
    let Y := fun P : D => ∑ h : H, y (P+h.val)
    ∀ P, P ∉ H → j (Y P)^2 = j (X P)^3 + a₂*j (X P)^2 +
      (a₂^2/3-L'.g₂/4)*j (X P) + (a₂^3/27-L'.g₂*a₂/12-L'.g₃/4) := by
  intro X Y P hP
  obtain ⟨z,hz⟩ := sur (ι P)
  have away : z ∉ L'.lattice := by
    intro h
    obtain ⟨Q,hQ,eq⟩ := (wide z).mpr h
    exact hP ((inj (eq.trans hz)) ▸ hQ)
  have zero : r 0 ∈ L.lattice := (ker _).mp (by rw [hr]; exact map_zero ι)
  obtain ⟨ax,ay⟩ := threeShiftVelu L L' r e he zero a₂ z
  have tr (h : H) : j (x (P+h.val)) = ℘[L] (z+r h) - a₂/3 ∧
      j (y (P+h.val)) = ℘'[L] (z+r h) / 2 := by
    apply coord
    · intro hzero
      apply hP
      rw [eq_neg_of_add_eq_zero_left hzero]
      exact H.neg_mem h.property
    · rw [map_add,hz,hr,map_add]
  have hx : j (X P) = ℘[L'] z - a₂/3 := by
    unfold X
    rw [map_sub,map_sum,map_sum,ax]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun h _ => (tr h).1) ?_
    apply Finset.sum_congr rfl
    intro h hh
    exact (coord h.val (fun h0 => (Finset.mem_erase.mp hh).1 (Subtype.ext h0)) _ (hr h)).1
  have hy : j (Y P) = ℘'[L'] z / 2 := by
    unfold Y
    rw [map_sum,ay]
    exact Finset.sum_congr rfl fun h _ => (tr h).2
  rw [hx,hy]
  exact threeShiftVeluCurve L' a₂ z away

#print axioms deuring72_velu_complex
end Q484.CrystalFull
