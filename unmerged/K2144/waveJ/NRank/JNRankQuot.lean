import Q484.Unnumbered20.LatticeActualNext

namespace Q484.Height

theorem projection_of_primeToPKernel {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (p : ℕ) (ι : X →+ Y) (cont : Continuous ι) (dense : DenseRange ι)
    (kernel : ∀ x, ι x = 0 → ∃ m : ℕ, Nat.Coprime m p ∧ m • x = 0) :
    ∀ n : ℕ, ∃ r : Y →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
      ∀ x, r (ι x) = QuotientAddGroup.mk x := by
  classical
  have onto : Function.Surjective ι := by
    intro y
    have hy := dense y
    rw [(isCompact_range cont).isClosed.closure_eq] at hy
    exact hy
  intro n
  let q := QuotientAddGroup.mk' (p^n • AddMonoidHom.id X : X →+ X).range
  have agree : ∀ x z, ι x = ι z → q x = q z := by
    intro x z hx
    obtain ⟨m, hm, hz⟩ := kernel (x - z) (by rw [map_sub, hx, sub_self])
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    obtain ⟨a, b, hab⟩ : IsCoprime (m : ℤ) ((p ^ n : ℕ) : ℤ) := by
      refine ⟨Nat.gcdA m (p^n), Nat.gcdB m (p^n), ?_⟩
      have h := Nat.gcd_eq_gcd_ab m (p^n)
      rw [(hm.pow_right n).gcd_eq_one, Nat.cast_one] at h
      simpa only [mul_comm] using h.symm
    refine ⟨b • (x - z), ?_⟩
    change (p ^ n : ℕ) • (b • (x - z)) = x - z
    have he := congrArg (fun k : ℤ => k • (x - z)) hab
    simp only [add_smul, mul_smul, natCast_zsmul, hz, smul_zero, zero_add, one_smul] at he
    rw [smul_comm]
    exact he
  choose s hs using onto
  refine ⟨{ toFun := fun y => q (s y)
            map_zero' := by rw [agree (s 0) 0 (by rw [hs, map_zero]), map_zero]
            map_add' := by
              intro y z
              rw [agree (s (y + z)) (s y + s z) (by rw [hs, map_add, hs, hs]), map_add] },
          fun x => agree (s (ι x)) x (hs _)⟩

end Q484.Height
