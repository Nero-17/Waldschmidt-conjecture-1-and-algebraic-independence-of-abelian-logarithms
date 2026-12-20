import Q484.Crystal.TraceSlopeOrbit
import Q484.Crystal.TraceSlopeOutside
import Q484.Crystal.TraceSlopeTelescope
import Q484.HeightFull.HValuePeriodGroup
namespace Q484.Height
open Q484.Crystal
variable {G K L : Type} [AddCommGroup G] [Field K] [NormedField L] [IsUltrametricDist L]
theorem torsion_b_coset (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (x b : G → K) (N : ℕ) (pos : 0 < N) (h : ¬ p ∣ N)
    (card : Nat.card {P : G // N • P = 0} = N^2)
    (hx : ∀ P, N • P = 0 → P ≠ 0 → ‖g (x P)‖ ≤ (p:ℝ)^2)
    (sq : ∀ P T, N • P = 0 → N • T = 0 → P ≠ 0 → T ≠ 0 → P ≠ T → P ≠ -T →
      (b P + b T - b (P+T))^2 = x P + x T + x (P+T))
    (T : G) (ht : N • T = 0) (nt : T ≠ 0) : ‖g (b T)‖ ≤ (p:ℝ) := by
  obtain ⟨R,hr,out⟩ := trace_slope_outside card T ht nt pos
  let s := fun i : ℕ => g (b (R+i • T) + b T - b (R+i • T+T))
  have tel := trace_slope_telescope (g ∘ b) R T N s ht (by
    intro i _
    simp only [s, Function.comp_apply, map_sub,map_add,add_nsmul,one_nsmul,← add_assoc]
    ring)
  have hu : ‖(N:L)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) N, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr h)
  have hs (i : ℕ) : ‖s i‖ ≤ (p:ℝ) := by
    obtain ⟨ne,ne₁,ne₂,_⟩ := trace_slope_orbit_outside ht out i
    have kill : N • (R+i • T) = 0 := by
      rw [nsmul_add,← mul_nsmul,Nat.mul_comm i N,mul_nsmul,ht,hr,nsmul_zero,add_zero]
    have nn : R+i • T+T ≠ 0 := fun e => ne₂ (eq_neg_of_add_eq_zero_left e)
    apply le_of_sq_le_sq _ (by positivity)
    rw [← norm_pow]
    unfold s
    rw [← map_pow,sq _ _ kill ht ne nt ne₁ ne₂,map_add,map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx _ kill ne) (hx _ ht nt)))
      (hx _ (by rw [nsmul_add,kill,ht,add_zero]) nn))
  have sum (n : ℕ) : ‖∑ i ∈ Finset.range n, s i‖ ≤ (p:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (hs n))
  have hn := sum N
  rwa [← tel,norm_mul,hu,one_mul] at hn
#print axioms torsion_b_coset
end Q484.Height

