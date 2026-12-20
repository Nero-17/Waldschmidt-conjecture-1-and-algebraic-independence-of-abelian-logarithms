import Q484.HeightFull.ChosenPsiChartDouble
import Q484.HeightFull.ChosenPsiFlowClear
import Q484.HeightFull.ChosenPsiDoubleExpClear
import Q484.HeightFull.ChosenPsiLongXDouble
import Q484.HeightFull.ChosenPsiSUnit
import Q484.HeightDisk.LongEquation
namespace Q484.Signed.Direct
open Q484.HeightDisk PowerSeries
variable {K : Type} [NormedField K] [CharZero K] {S : Subring K}
set_option maxHeartbeats 1200000

theorem psiDoubleClear.scale {d b : ℕ} {f : PowerSeries K} (hf : psiDoubleClear S b d f)
    (r : ℕ) : psiDoubleClear S (r*b) d f := by
  intro n
  rw [Nat.cast_mul,mul_pow,mul_assoc,mul_assoc, ← mul_assoc ((b:K)^n)]
  exact S.mul_mem (S.pow_mem (psiDoubleClear.nat_mem S r) n) (hf n)

theorem psiScalarSeries_double {d b : ℕ} {f : PowerSeries K} (hf : psiDoubleClear S b d f)
    (hf0 : constantCoeff f = 1) :
    constantCoeff (scalarSeries f) = 1 ∧ psiDoubleClear S (2*b) (d+2) (scalarSeries f) := by
  obtain ⟨hc,hs⟩ := hf.sigmaExp
  refine ⟨?_, ((psiSUnit_double hf hf0).inc (by omega)).mul ((hs.inv_of_one hc).scale 2)⟩
  rw [scalarSeries,map_mul,psiSUnit_one hf0,constantCoeff_inv,sigmaSeries,hc,inv_one,one_mul]

theorem psiFlow_double (b : ℕ) (V T : PowerSeries K) (hv : ∀ n, coeff n V ∈ S)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) V) :
    psiDoubleClear S b 1 T := by
  intro n
  have hd : (n+1).factorial ∣ (2*n).factorial := by
    by_cases hn : n = 0
    · simp [hn]
    exact Nat.factorial_dvd_factorial (by omega)
  obtain ⟨a,ha⟩ := hd
  rw [pow_one,ha,Nat.cast_mul,mul_comm _ (a:K),mul_assoc,mul_assoc]
  exact S.mul_mem (S.pow_mem (psiDoubleClear.nat_mem S b) n)
    (S.mul_mem (psiDoubleClear.nat_mem S a) (psi_flow_clear S V T hv hflow n))

theorem psiLongScalar_double (b : ℕ) (E : WeierstrassCurve K) (W T : PowerSeries K)
    (hw : LongWEquation E W) (hflow : derivative (X*T) = subst (X*T) (longField E W))
    (hwc : ∀ n, coeff n W ∈ S) (hv : ∀ n, coeff n (longField E W) ∈ S)
    (hb : (b:K)*(E.b₂/12) ∈ S) :
    constantCoeff (scalarSeries (longX W⁻¹ T E.b₂)) = 1 ∧
    psiDoubleClear S (2*b) 3 (scalarSeries (longX W⁻¹ T E.b₂)) := by
  have hw0 : constantCoeff W = 1 := by unfold LongWEquation at hw; rw [hw]; simp
  have hz : constantCoeff (X*T) = 0 := by simp
  have cc (g : PowerSeries K) : constantCoeff (subst (X*T) g) = constantCoeff g :=
    constantCoeff_subst_of_constantCoeff_zero hz g
  have ht : constantCoeff T = 1 := by
    have h := congrArg (coeff 0) hflow
    rw [coeff_derivative,coeff_succ_X_mul,coeff_zero_eq_constantCoeff,
      cc] at h
    simpa [longField] using h
  have hW : psiDoubleClear S b 1 W := fun n => S.mul_mem
    (S.mul_mem (S.pow_mem (psiDoubleClear.nat_mem S b) n)
      (S.pow_mem (psiDoubleClear.nat_mem S _) 1)) (hwc n)
  exact psiScalarSeries_double
    (longX_double (hW.inv_of_one hw0) (psiFlow_double b _ _ hv hflow) ht hb)
    (longX_equation E W T hw hflow).1

#print axioms psiLongScalar_double
end Q484.Signed.Direct
