import Q484.SingleCrystal.DyadicStreamClear
namespace Q484.SingleCrystal
open Q484.Tensor Q484.HeightGrid Q484.Smooth NumberField MvPolynomial Q484.Upper
open scoped Classical
variable {F X V Z : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
  {P : Z → Matrix X X (MvPolynomial V F)} {raw : Z → Matrix X X F}
  {k d : ℕ} {M prec δ : ℝ} {D : Ideal (𝓞 F)}

theorem streamWordBound (L : List Z) (hl : L.length ≤ k)
    (hd : ∀ z i j, (P z i j).totalDegree ≤ d)
    (hc : ∀ z i j, gridIdealClear D (P z i j)) (i j : X) :
    ((L.map P).prod i j).totalDegree ≤ k*d ∧ gridIdealClear (D^k) ((L.map P).prod i j) :=
  ⟨(polyWordDegree P L hd i j).trans (Nat.mul_le_mul_right d hl),
    gridIdealClear.wordBound hc L hl i j⟩

theorem streamWordPair {K : Type} [NormedField K] [IsUltrametricDist K]
    (σ : F →+* K) (x : V → K) (L : List Z) (hl : L.length ≤ k)
    (hm : 0 ≤ M) (hslack : M*k ≤ 40*(δ-prec))
    (hp : ∀ z i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*δ)) (σ (raw z i j))
      (eval x (MvPolynomial.map σ (P z i j)))) (i j : X) :
    localPair ((2:ℝ)^(M*(k+1))) ((2:ℝ)^(-40*prec)) (σ ((L.map raw).prod i j))
      (eval x (MvPolynomial.map σ ((L.map P).prod i j))) := by
  have h := rawDigit σ (fun a b => IsUltrametricDist.norm_add_le_max a b) x P raw L
    (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hm)
    (show 0 ≤ (2:ℝ)^(-40*δ) by positivity) hl (fun z _ => hp z) i j
  have h₀ : 0 < (2:ℝ) := by norm_num
  rw [← Real.rpow_mul_natCast h₀.le,← Real.rpow_mul_natCast h₀.le,← Real.rpow_add h₀] at h
  push_cast at h
  exact ⟨h.1,h.2.1,h.2.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))⟩

#print axioms streamWordBound
#print axioms streamWordPair
end Q484.SingleCrystal
