import Q484.HeightGrid.MarkConstant
import Q484.Division.IntegralNorm
namespace Q484.HeightGrid
open NumberField MvPolynomial
variable {I J X Y F K : Type} [Field F] [NumberField F] [NormedField K]
    [IsUltrametricDist K] [Nonempty (MarkParam I J)]
theorem MatrixExpansion.chosen_input
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (M : Matrix X Y F)
    {base N factor cut e q u v : ℕ} {B : ℝ}
    (hu : u ≤ e+q) (hv : v ≤ e+q) (hB : 0 ≤ B)
    {D : Ideal (𝓞 F)} (hD : ((base^u*N^v : ℕ) : 𝓞 F) ∈ D)
    (hint : ∀ i j, Q484.Smooth.IdealClears D (M i j))
    {a : 𝓞 F} (ha : a ∈ D) (price : 1 ≤ ‖σ (algebraMap (𝓞 F) F a)‖ * B) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut e q B (M.map σ) := by
  refine MatrixExpansion.constant_of_ideal c _ R σ (by intro y; simp) M hu hv hB hD hint ?_
  intro i j
  obtain ⟨b, hb⟩ := hint i j a ha
  have hi := Q484.Division.integral_norm_le_one σ b
  rw [← hb, map_mul, norm_mul] at hi
  have hp : 0 < ‖σ (algebraMap (𝓞 F) F a)‖ := by
    by_contra! hn
    exact (not_lt_of_ge (price.trans (mul_nonpos_of_nonpos_of_nonneg hn hB))) zero_lt_one
  exact le_of_mul_le_mul_left (hi.trans price) hp

#print axioms MatrixExpansion.chosen_input
end Q484.HeightGrid
