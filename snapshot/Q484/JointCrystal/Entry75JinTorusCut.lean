import Q484.JointCrystal.Entry75JinCoordinateCut
import Q484.HeightFull.ChosenTorusCoordinate
import Q484.HeightDisk.DiskValue
import Q484.HeightDisk.HKernel
import Q484.Mixed.ExpTail
namespace Q484.HeightGrid
open Q484.HeightDisk Q484.Tensor MvPolynomial
noncomputable section
variable {F L V : Type} [Field F] [CharZero F] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2500000
variable (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]

def jinTorusLayer (a : ℕ → F) (s : F) (i : V) (n : ℕ) : MvPolynomial V F :=
  C (a n) * (C s * X i)^n

theorem jinTorusCut (g : F →+* L) (a : ℕ → F) (s : F) (i : V) (pt : V → L)
    (cut : ℕ) (y : L) (h : HasSum (fun n => g (a n) * (g s * pt i)^n) y)
    (hb : ∀ n, ‖g (a n) * (g s * pt i)^n‖ ≤ ((p:ℝ)⁻¹)^n) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1)) y
      (eval pt (MvPolynomial.map g (jetCut (jinTorusLayer a s i) (2*cut+1)))) := by
  let φ := (eval pt).comp (MvPolynomial.map g)
  have e (n : ℕ) : φ (jinTorusLayer a s i n) = g (a n) * (g s * pt i)^n := by
    simp [φ,jinTorusLayer]
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hr := inv_lt_one_of_one_lt₀ hp1
  have hu : 0 ≤ (p:ℝ)⁻¹ := by positivity
  obtain ⟨he,hy⟩ := jetCut_error IsUltrametricDist.norm_add_le_max (jinTorusLayer a s i)
    φ (2*cut+1) 1 (p:ℝ)⁻¹ zero_le_one hu hr.le (by intro n; rw [e,one_mul]; exact hb n) y
    (by simpa only [e] using h)
  rw [one_mul,show 2*cut+1+1=2*(cut+1) by omega,pow_mul,inv_pow] at he
  refine ⟨hy,?_,he⟩
  have ht := IsUltrametricDist.norm_add_le_max y (-(y - φ (jetCut (jinTorusLayer a s i) (2*cut+1))))
  rw [norm_neg,← sub_eq_add_neg,sub_sub_cancel] at ht
  exact ht.trans (max_le hy (he.trans (pow_le_one₀ (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by decide))).le)))

theorem jinTorusH (g : F →+* L) (S : PowerSeries F) (i : V) (pt : V → L)
    (cut : ℕ) (hs : UnitBound ((p:ℝ)^5) (PowerSeries.map g S))
    (hq : ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1)) (hValue (PowerSeries.map g S) (pt i))
      (eval pt (MvPolynomial.map g (jetCut (jinTorusLayer (fun n => PowerSeries.coeff n S) 1 i)
        (2*cut+1)))) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hb (n : ℕ) : ‖PowerSeries.coeff n (PowerSeries.map g S) * (pt i)^n‖ ≤ ((p:ℝ)⁻¹)^n := by
    rw [norm_mul,norm_pow]
    refine (mul_le_mul (hs.2 n) (pow_le_pow_left₀ (norm_nonneg _) hq n)
      (by positivity) (by positivity)).trans ?_
    rw [← mul_pow,show (p:ℝ)^5*((p:ℝ)^6)⁻¹=(p:ℝ)⁻¹ by field_simp]
  apply jinTorusCut p
  · unfold hValue
    simpa only [PowerSeries.coeff_map,map_one,one_mul] using
      ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).of_norm_bounded hb).hasSum
  · simpa only [PowerSeries.coeff_map,map_one,one_mul] using hb

open NormedSpace

theorem jinTorusExpBall (x : L) (hx : ‖x‖ ≤ ((p:ℝ)^2)⁻¹) :
    x ∈ Metric.eball (0 : L) (expSeries L L).radius := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hn : ‖(p:L)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p,norm_algebraMap',Padic.norm_p]
  have hr := inv_lt_one_of_one_lt₀ hp1
  have hpow : ((p:ℝ)⁻¹)^(p-1) ≤ ‖(p:L)‖ := by
    rw [hn]
    exact pow_le_of_le_one (by positivity) hr.le (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  rw [Metric.mem_eball, edist_zero_right]
  refine lt_of_lt_of_le ?_ (Q484.Mixed.expSeries_radius_ge_of_pow hp.out (hn.trans_lt hr)
    (r := ⟨(p:ℝ)⁻¹, by positivity⟩) hr.le hpow)
  apply ENNReal.coe_lt_coe.mpr
  change ‖x‖ < (p:ℝ)⁻¹
  exact hx.trans_lt (inv_lt_inv₀ (by positivity) (by positivity) |>.mpr
    (by rw [pow_two]; exact lt_mul_self hp1))

theorem jinTorusExp (g : F →+* L) (s : F) (i : V) (pt : V → L)
    (cut : ℕ) (hx : ‖g s * pt i‖ ≤ ((p:ℝ)^2)⁻¹) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1)) (exp (g s * pt i))
      (eval pt (MvPolynomial.map g (jetCut (jinTorusLayer (fun n => (n.factorial : F)⁻¹) s i)
        (2*cut+1)))) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  apply jinTorusCut p
  · simpa only [map_inv₀,map_natCast,div_eq_inv_mul] using
      (expSeries_div_hasSum_exp_of_mem_ball L _ (jinTorusExpBall p _ hx))
  · intro n
    rw [map_inv₀,map_natCast,← div_eq_inv_mul,norm_div,norm_pow]
    have hf := hJet_factorial p L n
    rw [div_le_iff₀ ((pow_pos (by positivity : 0 < (p:ℝ)⁻¹) n).trans_le hf)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hx n).trans ?_
    rw [← inv_pow,pow_two,mul_pow]
    exact mul_le_mul_of_nonneg_left hf (by positivity)

#print axioms jinTorusExp
#print axioms jinTorusH
end
end Q484.HeightGrid
