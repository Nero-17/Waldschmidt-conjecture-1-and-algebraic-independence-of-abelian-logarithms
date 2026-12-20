import Q484.HeightFull.HValueJetPeriodLong
namespace Q484.Height
open Q484.Crystal Q484.CrystalFull
set_option maxHeartbeats 1300000
variable {G K : Type} [AddCommGroup G] [Field K]
theorem torsion_b_coset_arch (g : K →+* ℂ) (x b : G → K) (N : ℕ) (pos : 0 < N)
    {B : ℝ} (hB : 0 ≤ B)
    (card : Nat.card {P : G // N • P = 0} = N^2)
    (hx : ∀ P, N • P = 0 → P ≠ 0 → ‖g (x P)‖ ≤ B^2)
    (sq : ∀ P T, N • P = 0 → N • T = 0 → P ≠ 0 → T ≠ 0 → P ≠ T → P ≠ -T →
      (b P + b T - b (P+T))^2 = x P + x T + x (P+T))
    (T : G) (ht : N • T = 0) (nt : T ≠ 0) : ‖g (b T)‖ ≤ 2*B := by
  obtain ⟨R,hr,out⟩ := trace_slope_outside card T ht nt pos
  let s := fun i : ℕ => g (b (R+i • T) + b T - b (R+i • T+T))
  have tel := trace_slope_telescope (g ∘ b) R T N s ht (by
    intro i _
    simp only [s, Function.comp_apply, map_sub,map_add,add_nsmul,one_nsmul,← add_assoc]
    ring)
  have hs (i : ℕ) : ‖s i‖ ≤ 2*B := by
    obtain ⟨ne,ne₁,ne₂,_⟩ := trace_slope_orbit_outside ht out i
    have kill : N • (R+i • T) = 0 := by
      rw [nsmul_add,← mul_nsmul,Nat.mul_comm i N,mul_nsmul,ht,hr,nsmul_zero,add_zero]
    have nn : R+i • T+T ≠ 0 := fun e => ne₂ (eq_neg_of_add_eq_zero_left e)
    apply le_of_sq_le_sq _ (by positivity)
    rw [← norm_pow]
    unfold s
    rw [← map_pow,sq _ _ kill ht ne nt ne₁ ne₂,map_add,map_add]
    have sum := norm_add_le (g (x (R+i • T)) + g (x T)) (g (x (R+i • T+T)))
    have hk : N • (R+i • T+T) = 0 := by rw [nsmul_add,kill,ht,add_zero]
    nlinarith only [sum,norm_add_le (g (x (R+i • T))) (g (x T)),hx _ kill ne,
      hx _ ht nt,hx _ hk nn,sq_nonneg B]
  have hn := (norm_sum_le (Finset.range N) s).trans
    (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range N) => hs i))
  rw [← tel,norm_mul,Complex.norm_natCast,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hn
  exact le_of_mul_le_mul_left hn (by positivity : (0:ℝ) < N)

#print axioms torsion_b_coset_arch
end Q484.Height
