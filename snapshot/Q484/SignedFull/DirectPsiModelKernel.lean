import Q484.HeightFull.ChosenKernelBound
import Q484.SignedFull.DirectPsiModelRecv

namespace Q484.Signed.Direct
open Q484.HeightGrid
variable {F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [IsUltrametricDist K]

theorem psiModelKernel (E : WeierstrassCurve F)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂)
    (h3 : IsIntegral ℤ E.a₃) (h4 : IsIntegral ℤ E.a₄)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (σ : F →+* K) :
    ∀ i m, ‖σ ((psiHKernel (E.c₄/12) i).coeff m)‖ ≤ ((p:ℝ)^(24+1:ℕ))^(i+1) := by
  refine psiHKernel_coeff_bound p σ 24 (E.c₄/12) (by decide) ?_
  rw [show ((24:ℕ):F)*(E.c₄/12/2) = E.c₄ by push_cast; ring]
  have two : IsIntegral ℤ (2:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 2)
  have four : IsIntegral ℤ (4:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 4)
  have n24 : IsIntegral ℤ (24:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 24)
  have hb : IsIntegral ℤ E.b₂ := (h1.pow 2).add (four.mul h2)
  exact (hb.pow 2).sub (n24.mul ((two.mul h4).add (h1.mul h3)))

#print axioms psiModelKernel
end Q484.Signed.Direct
