import Q484.MixedSlots.ThreeGridZeroBadNormN7
import Q484.Division.IntegralNorm

namespace Q484.Crystal.NeroFirstCopy
open Q484.Local MvPolynomial
open scoped NumberField Classical

theorem threeGridZeroBadIntegralN7 {F V I Ω S : Type} [Field F] [NumberField F]
    {E : S → Type} [∀ v, NormedField (E v)] [∀ v, IsUltrametricDist (E v)]
    (embed : ∀ v, F →+* E v) (point : ∀ v, V → E v) (perm : S → Equiv.Perm I)
    (raw : Ω → Matrix I I (MvPolynomial V F)) (den : S → 𝓞 F)
    {R H : ℝ} {D : ℕ} (hx : ∀ v a, ‖point v a‖ ≤ R)
    (clear : ∀ v u i j m, IsIntegral ℤ
      (algebraMap (𝓞 F) F (den v) * (raw u i j).coeff m))
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ D)
    (price : ∀ v, (max 1 R)^D ≤ (2 : ℝ)^H * ‖embed v (algebraMap (𝓞 F) F (den v))‖) :
    ∀ v u i j, ‖(((waveShear (perm v) (raw u)).map (MvPolynomial.map (embed v))).map
      (eval (point v))) i j‖ ≤ (2 : ℝ)^H := by
  intro v u i j
  have hne : algebraMap (𝓞 F) F (den v) ≠ 0 := by
    intro h
    have hb := price v
    rw [h, map_zero, norm_zero, mul_zero] at hb
    exact (not_le.mpr (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) R)) D)) hb
  refine threeGridZeroBadNormN7 (embed v) (point v) (perm v) (raw u) _ hne
    (hx v) ?_ (hd u) ?_ i j
  · intro a b m
    exact Q484.Division.integral_norm_le_one (embed v) (⟨_,clear v u a b m⟩ : 𝓞 F)
  · rw [mul_comm]
    exact price v

#print axioms threeGridZeroBadIntegralN7
end Q484.Crystal.NeroFirstCopy
