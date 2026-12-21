import Q484.MixedSlots.ThreeShiftEtaCompactN7
namespace Q484.MixedSlots
open Q484.Crystal Q484.ChartPhysical
open scoped PeriodPair
theorem threeGridTripleShiftLiftN7 (L : PeriodPair) (N : ℕ) [NeZero N]
    (η : L.lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ t ∉ L.lattice, ∀ p : L.lattice.toAddSubgroup,
      tracePeriodZeta L (t + p.val) = tracePeriodZeta L t + η p)
    {G : Type*} [AddGroup G] (q : ℂ →+ G)
    (hker : q.ker ≤ L.lattice.toAddSubgroup)
    (b c z w : ℂ) (hz : z + b ∉ L.lattice) (he : q z = q w)
    (v u : L.lattice.toAddSubgroup) (hv : v.val = N • z) (hu : u.val = N • w) :
    w + b ∉ L.lattice ∧
    ![η u / (N : ℂ) + c - tracePeriodZeta L (w + b), ℘[L] (w + b), ℘'[L] (w + b)] =
    ![η v / (N : ℂ) + c - tracePeriodZeta L (z + b), ℘[L] (z + b), ℘'[L] (z + b)] := by
  have hk : w - z ∈ q.ker := by
    change q (w - z) = 0
    rw [map_sub, he, sub_self]
  let p : L.lattice.toAddSubgroup := ⟨w - z, hker hk⟩
  have hw : z + p.val = w := by
    change z + (w - z) = w
    rw [add_comm, sub_add_cancel]
  have hb : (z + b) + p.val = w + b := by rw [add_right_comm, hw]
  have hu' : u = v + N • p := by
    apply Subtype.ext
    change u.val = v.val + N • p.val
    rw [hu, hv, ← nsmul_add, hw]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← hb, hu']
  constructor
  · intro h
    exact hz (by simpa using L.lattice.sub_mem h (show p.val ∈ L.lattice from p.property))
  · have hβ : η (v + N • p) / (N : ℂ) + c - tracePeriodZeta L (z + b + p.val) =
        η v / (N : ℂ) + c - tracePeriodZeta L (z + b) := by
      rw [map_add, map_nsmul, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hN,
        shift (z + b) hz p]
      ring
    have hx : ℘[L] (z + b + p.val) = ℘[L] (z + b) :=
      L.weierstrassP_add_coe (z + b) ⟨p.val, p.property⟩
    have hy : ℘'[L] (z + b + p.val) = ℘'[L] (z + b) :=
      L.derivWeierstrassP_add_coe (z + b) ⟨p.val, p.property⟩
    rw [hβ, hx, hy]
#print axioms threeGridTripleShiftLiftN7
end Q484.MixedSlots
