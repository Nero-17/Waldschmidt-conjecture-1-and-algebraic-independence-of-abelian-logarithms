import Q484.CrystalFull.JetShiftValue
import Q484.CrystalFull.JetEndpointRing

namespace Q484.CrystalFull
open Q484.Crystal PowerSeries
variable {σ K : Type*} [NormedField K] [IsUltrametricDist K] [Fintype σ]

theorem jetShiftMon_hasSum (a b : σ → K) (u : K) (d : σ →₀ ℕ) :
    HasSum (fun n => coeff n (jetShiftMon a b d) * u^n)
      (d.prod fun i m => (a+u•b) i ^ m) := by
  classical
  have hx : HasSum (jetEndpointTerm u X) u := by
    have h : jetEndpointTerm u X 1 = u := by simp [jetEndpointTerm]
    simpa only [h] using (hasSum_single (f := jetEndpointTerm u X) 1
      (fun n hn => by simp [jetEndpointTerm,coeff_X,hn,Ne.symm hn]))
  let x : jetConvergent u := ⟨X,hx.summable⟩
  have ex : jetAt u x = u := hx.tsum_eq
  choose c hc ec using jetAt_C u
  let f : jetConvergent u := ∏ i ∈ d.support, (c (a i) + x * c (b i)) ^ d i
  have hf : f.val = jetShiftMon a b d := by
    change (jetConvergent u).subtype f = _
    unfold f
    rw [map_prod]
    unfold jetShiftMon Finsupp.prod
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow,map_add,map_mul]
    change ((c (a i)).val + X * (c (b i)).val) ^ d i = (C (a i) + X * C (b i)) ^ d i
    rw [hc,hc]
  have ef : jetAt u f = d.prod fun i m => (a+u•b) i ^ m := by
    simp only [f,map_prod,map_pow,map_add,map_mul,ec,ex,Finsupp.prod,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
  rw [← hf,← ef,jetAt_apply]
  exact ((mem_jetConvergent u f.val).mp f.property).hasSum

theorem jetShiftLayer_hasSum (P : MvPowerSeries σ K) (a b : σ → K) (u : K) (D : ℕ) :
    HasSum (fun n => jetShiftLayer P a b D n * u^n)
      (∑ d ∈ jetShiftDegrees σ D, traceTransportTerm (a+u•b) P d) := by
  simpa only [jetShiftLayer,Finset.sum_mul,mul_assoc,traceTransportTerm] using
    hasSum_sum (s := jetShiftDegrees σ D)
      (fun d _ => (jetShiftMon_hasSum a b u d).mul_left (MvPowerSeries.coeff d P))

theorem jetShiftLayer_eval (P : MvPowerSeries σ K) (a b : σ → K) (u : K) (D : ℕ) :
    (∑' n, jetShiftLayer P a b D n * u^n) =
      ∑ d ∈ jetShiftDegrees σ D, traceTransportTerm (a+u•b) P d :=
  (jetShiftLayer_hasSum P a b u D).tsum_eq

theorem jetShiftLayer_total [CompleteSpace K] (P : MvPowerSeries σ K) (a b : σ → K)
    (u : K) {q r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (ha : ∀ i, ‖(a+u•b) i‖ ≤ r)
    (hP : ∀ d, ‖MvPowerSeries.coeff d P‖ ≤ q*((d.degree:ℝ)+1)) :
    (∑' D, ∑ d ∈ jetShiftDegrees σ D, traceTransportTerm (a+u•b) P d) =
      traceTransportValue (a+u•b) P := by
  have h := jetShiftSeries_constantCoeff P (a+u•b) b hr hr' ha hP
  rw [← coeff_zero_eq_constantCoeff,jetShiftSeries,coeff_mk] at h
  simpa only [Nat.zero_add,jetShiftLayer_zero] using h

end Q484.CrystalFull
