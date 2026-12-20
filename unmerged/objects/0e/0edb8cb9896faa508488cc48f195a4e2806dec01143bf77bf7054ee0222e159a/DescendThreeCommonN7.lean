import Q484.CrystalFull.DescendThreeAllN7
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull Q484.Height WeierstrassCurve.Affine
theorem descendThreeCommonN7
    {G H M M' L : Type} [AddCommGroup G] [AddCommGroup H]
    [Field M] [Field M'] [Field L] [CharZero L]
    (φ : M →+* L) (ψ : M' →+* L) (B : G → M) (C : H → M')
    (R T : G) (R' T' : H) (N : ℕ) [NeZero N]
    (ht : N • T = 0) (ht' : N • T' = 0) (s : ℕ → L)
    (h : ∀ i < N, φ (B (R + (i + 1) • T)) =
      φ (B (R + i • T)) + φ (B T) - s i)
    (h' : ∀ i < N, ψ (C (R' + (i + 1) • T')) =
      ψ (C (R' + i • T')) + ψ (C T') - s i) :
    φ (B T) = ψ (C T') := by
  have hN : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  apply mul_left_cancel₀ hN
  exact (trace_slope_telescope (fun P => φ (B P)) R T N s ht h).trans
    (trace_slope_telescope (fun P => ψ (C P)) R' T' N s ht' h').symm
#print axioms descendThreeCommonN7
end Q484.ChartPhysical
