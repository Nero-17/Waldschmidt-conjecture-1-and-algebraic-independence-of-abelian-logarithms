import Q484.MixedSlots.ThreeGridBetaRead

namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull
open scoped PeriodPair

theorem threeGridTriplePeriodN7 (L : PeriodPair) (N : ℕ) [NeZero N]
    (η : L.lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ u ∉ L.lattice, ∀ p : L.lattice.toAddSubgroup,
      tracePeriodZeta L (u + p.val) = tracePeriodZeta L u + η p)
    (z : ℂ) (hz : z ∉ L.lattice) (v p : L.lattice.toAddSubgroup)
    (hv : v.val = N • z) :
    (v + N • p).val = N • (z + p.val) ∧ z + p.val ∉ L.lattice ∧
    ![η (v + N • p) / (N : ℂ) - tracePeriodZeta L (z + p.val),
      ℘[L] (z + p.val), ℘'[L] (z + p.val)] =
    ![η v / (N : ℂ) - tracePeriodZeta L z, ℘[L] z, ℘'[L] z] := by
  refine ⟨?_, ?_, ?_⟩
  · change v.val + N • p.val = _
    rw [hv, nsmul_add]
  · intro h
    exact hz (by simpa using L.lattice.sub_mem h (show p.val ∈ L.lattice from p.property))
  · have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hβ : η (v + N • p) / (N : ℂ) - tracePeriodZeta L (z + p.val) =
        η v / (N : ℂ) - tracePeriodZeta L z := by
      rw [map_add, map_nsmul, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hN,
        shift z hz p]
      ring
    have hx : ℘[L] (z + p.val) = ℘[L] z := L.weierstrassP_add_coe z ⟨p.val, p.property⟩
    have hy : ℘'[L] (z + p.val) = ℘'[L] z := L.derivWeierstrassP_add_coe z ⟨p.val, p.property⟩
    rw [hβ, hx, hy]

#print axioms threeGridTriplePeriodN7
end Q484.ChartPhysical
