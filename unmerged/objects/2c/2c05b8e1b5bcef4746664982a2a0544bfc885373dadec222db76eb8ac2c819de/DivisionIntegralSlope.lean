import Q484.HeightFull.DivisionIntegral

namespace Q484.Height
open Polynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]

theorem division_ord_integral (d : ℕ) (x Y b₂ b₄ b₆ : K)
    (hx : IsIntegral ℤ ((d:K)*x))
    (h₂ : IsIntegral ℤ b₂) (h₄ : IsIntegral ℤ b₄) (h₆ : IsIntegral ℤ b₆)
    (eq : Y^2 = 4*x^3+b₂*x^2+2*b₄*x+b₆) :
    IsIntegral ℤ ((d:K)^2*Y) := by
  have hd : IsIntegral ℤ (d:K) := isIntegral_natCast d
  have four : IsIntegral ℤ (4:K) := by simpa using (isIntegral_natCast (R := ℤ) (B := K) 4)
  have two : IsIntegral ℤ (2:K) := by simpa using (isIntegral_natCast (R := ℤ) (B := K) 2)
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [mul_pow,eq]
  convert ((((four.mul hd).mul (hx.pow 3)).add
    ((h₂.mul (hd.pow 2)).mul (hx.pow 2))).add
      (((two.mul h₄).mul (hd.pow 3)).mul hx)).add ((hd.pow 4).mul h₆) using 1
  ring

theorem division_slope_integral (d N : ℕ) (x t x' b₂ m : K)
    (hx : IsIntegral ℤ ((d:K)*x)) (ht : IsIntegral ℤ ((N:K)^2*t))
    (hx' : IsIntegral ℤ ((d:K)*x')) (h₂ : IsIntegral ℤ b₂)
    (eq : m^2 = (x+b₂/12)+(t+b₂/12)+(x'+b₂/12)) :
    IsIntegral ℤ (12*(d:K)*N*m) := by
  have hd : IsIntegral ℤ (d:K) := isIntegral_natCast d
  have hn : IsIntegral ℤ (N:K) := isIntegral_natCast N
  have c : IsIntegral ℤ (144:K) := by simpa using (isIntegral_natCast (R := ℤ) (B := K) 144)
  have c' : IsIntegral ℤ (36:K) := by simpa using (isIntegral_natCast (R := ℤ) (B := K) 36)
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [mul_pow,eq]
  convert (((c.mul hd).mul (hn.pow 2)).mul (hx.add hx')).add
    (((c.mul (hd.pow 2)).mul ht).add (((c'.mul (hd.pow 2)).mul (hn.pow 2)).mul h₂)) using 1
  ring

theorem division_b_integral {T : Type} [Fintype T] (d N : ℕ) (b b₀ : K) (m : T → K)
    (hb : IsIntegral ℤ ((d:K)*b₀)) (hm : ∀ i, IsIntegral ℤ (12*(d:K)*N*m i))
    (eq : ∑ i, m i = (N:K)^2*b-N*b₀) :
    IsIntegral ℤ (12*(d:K)*N^3*b) := by
  have sum : IsIntegral ℤ (∑ i, 12*(d:K)*N*m i) :=
    (integralClosure ℤ K).sum_mem (fun i _ => hm i)
  rw [← Finset.mul_sum,eq] at sum
  have c : IsIntegral ℤ (12:K) := by simpa using (isIntegral_natCast (R := ℤ) (B := K) 12)
  have hn : IsIntegral ℤ (N:K) := isIntegral_natCast N
  convert sum.add ((c.mul (hn.pow 2)).mul hb) using 1
  ring

end
end Q484.Height
