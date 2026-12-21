import Q484.CrystalFull.JetMovingEndpoint
import Q484.Crystal.TraceTransportGauge

namespace Q484.CrystalFull
open Matrix PowerSeries Q484.Crystal
variable {K : Type*} [NormedField K] [IsUltrametricDist K] (u : K)

theorem jetEndpointMatrix_mul_mem (P Q : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (hP : ∀ i j, P i j ∈ jetConvergent u) (hQ : ∀ i j, Q i j ∈ jetConvergent u) :
    ∀ i j, (P*Q) i j ∈ jetConvergent u := by
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact (jetConvergent u).add_mem ((jetConvergent u).mul_mem (hP i 0) (hQ 0 j))
    ((jetConvergent u).mul_mem (hP i 1) (hQ 1 j))

theorem jetEndpointMatrix_mul (P Q : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (hP : ∀ i j, P i j ∈ jetConvergent u) (hQ : ∀ i j, Q i j ∈ jetConvergent u) :
    jetEndpointMatrix u (P*Q) (jetEndpointMatrix_mul_mem u P Q hP hQ) =
      jetEndpointMatrix u P hP * jetEndpointMatrix u Q hQ := by
  ext i j
  let p (k : Fin 2) : jetConvergent u := ⟨P i k,hP i k⟩
  let q (k : Fin 2) : jetConvergent u := ⟨Q k j,hQ k j⟩
  have he : (⟨(P*Q) i j,jetEndpointMatrix_mul_mem u P Q hP hQ i j⟩ : jetConvergent u) =
      p 0 * q 0 + p 1 * q 1 := by
    apply Subtype.ext
    change (P*Q) i j = P i 0 * Q 0 j + P i 1 * Q 1 j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  change jetAt u (⟨(P*Q) i j,jetEndpointMatrix_mul_mem u P Q hP hQ i j⟩ : jetConvergent u) = _
  rw [he,map_add,map_mul,map_mul]
  rfl

theorem jetEndpointMatrix_C_mem (B : Matrix (Fin 2) (Fin 2) K) :
    ∀ i j, B.map PowerSeries.C i j ∈ jetConvergent u := by
  intro i j
  obtain ⟨f,hf,_⟩ := jetAt_C u (B i j)
  rw [Matrix.map_apply,← hf]
  exact f.property

theorem jetEndpointMatrix_C (B : Matrix (Fin 2) (Fin 2) K) :
    jetEndpointMatrix u (B.map PowerSeries.C) (jetEndpointMatrix_C_mem u B) = B := by
  ext i j
  obtain ⟨f,hf,ef⟩ := jetAt_C u (B i j)
  exact (congrArg (jetAt u) (Subtype.ext hf.symm)).trans ef

theorem jetEndpointMatrix_gauge_mem (c : PowerSeries K) (hc : c ∈ jetConvergent u) :
    ∀ i j, traceGauge (-c) i j ∈ jetConvergent u := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [traceGauge,hc]

theorem jetEndpointMatrix_gauge (c : PowerSeries K) (hc : c ∈ jetConvergent u) :
    jetEndpointMatrix u (traceGauge (-c)) (jetEndpointMatrix_gauge_mem u c hc) =
      traceGauge (-(jetAt u ⟨c,hc⟩)) := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact map_one (jetAt u)
  · exact map_zero (jetAt u)
  · exact map_neg (jetAt u) (⟨c,hc⟩ : jetConvergent u)
  · exact map_one (jetAt u)

theorem jetEndpointMatrix_gauge_mul_C (c : PowerSeries K) (hc : c ∈ jetConvergent u)
    (P : Matrix (Fin 2) (Fin 2) (PowerSeries K)) (hP : ∀ i j, P i j ∈ jetConvergent u)
    (B : Matrix (Fin 2) (Fin 2) K)
    (h : ∀ i j, (traceGauge (-c) * P * B.map PowerSeries.C) i j ∈ jetConvergent u) :
    jetEndpointMatrix u (traceGauge (-c) * P * B.map PowerSeries.C) h =
      traceGauge (-(jetAt u ⟨c,hc⟩)) * jetEndpointMatrix u P hP * B := by
  have hg := jetEndpointMatrix_gauge_mem u c hc
  have hp := jetEndpointMatrix_mul_mem u _ _ hg hP
  rw [jetEndpointMatrix_mul u _ _ hp (jetEndpointMatrix_C_mem u B),
    jetEndpointMatrix_mul u _ _ hg hP,jetEndpointMatrix_gauge u c hc,jetEndpointMatrix_C]

end Q484.CrystalFull
