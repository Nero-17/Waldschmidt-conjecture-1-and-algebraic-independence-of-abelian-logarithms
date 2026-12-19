import Q484.MixedSlots.ThreeGridTriplePeriodN7
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Crystal
open scoped PeriodPair
theorem threeGridTripleLiftN7 (L : PeriodPair) (N : ℕ) [NeZero N]
    (η : L.lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ u ∉ L.lattice, ∀ p : L.lattice.toAddSubgroup,
      tracePeriodZeta L (u + p.val) = tracePeriodZeta L u + η p)
    {G : Type*} [AddGroup G] (q : ℂ →+ G)
    (hker : q.ker ≤ L.lattice.toAddSubgroup)
    (z w : ℂ) (hz : z ∉ L.lattice) (he : q z = q w)
    (v u : L.lattice.toAddSubgroup) (hv : v.val = N • z) (hu : u.val = N • w) :
    w ∉ L.lattice ∧
    ![η u / (N : ℂ) - tracePeriodZeta L w, ℘[L] w, ℘'[L] w] =
    ![η v / (N : ℂ) - tracePeriodZeta L z, ℘[L] z, ℘'[L] z] := by
  have hk : w - z ∈ q.ker := by
    change q (w - z) = 0
    rw [map_sub, he, sub_self]
  let p : L.lattice.toAddSubgroup := ⟨w - z, hker hk⟩
  have hw : z + p.val = w := by
    change z + (w - z) = w
    rw [add_comm, sub_add_cancel]
  obtain ⟨hval, hreg, htr⟩ := threeGridTriplePeriodN7 L N η shift z hz v p hv
  rw [hw] at hval hreg htr
  have hsub : v + N • p = u := Subtype.ext (hval.trans hu.symm)
  rw [hsub] at htr
  exact ⟨hreg, htr⟩
#print axioms threeGridTripleLiftN7
end Q484.MixedSlots
