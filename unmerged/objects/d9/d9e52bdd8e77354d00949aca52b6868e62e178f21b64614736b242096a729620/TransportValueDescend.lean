import Q484.CrystalFull.TransportLineEndpoint
namespace Q484.CrystalFull
open PowerSeries Filter Topology
variable {K E : Type} [NormedField K] [NormedField E] [IsUltrametricDist K] [IsUltrametricDist E]
    [CompleteSpace K] [CompleteSpace E]
set_option Elab.async false
theorem transport_value_descend (ι : K →+* E) (hi : Isometry ι) (u : K)
    (P : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (c : ∀ i j, PowerSeries.map ι (P i j) ∈ jetConvergent (ι u)) :
    ∃ h : ∀ i j, P i j ∈ jetConvergent u,
      (jetEndpointMatrix u P h).map ι =
        jetEndpointMatrix (ι u) (P.map (PowerSeries.map ι)) c := by
  have eq (i j : Fin 2) (n : ℕ) :
      jetEndpointTerm (ι u) (PowerSeries.map ι (P i j)) n = ι (jetEndpointTerm u (P i j) n) := by
    simp only [jetEndpointTerm, coeff_map, map_mul, map_pow]
  have h (i j) : Summable (jetEndpointTerm u (P i j)) := by
    have he : Summable (jetEndpointTerm (ι u) (PowerSeries.map ι (P i j))) := c i j
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      tendsto_zero_iff_norm_tendsto_zero] at he ⊢
    have hn (x : K) : ‖ι x‖ = ‖x‖ := by
      simpa only [map_zero,dist_zero_right] using hi.dist_eq x 0
    simpa only [Function.comp_def,eq,hn] using he
  refine ⟨h,?_⟩
  apply Matrix.ext
  intro i j
  change ι (∑' n, jetEndpointTerm u (P i j) n) =
    ∑' n, jetEndpointTerm (ι u) (PowerSeries.map ι (P i j)) n
  exact ((show HasSum (jetEndpointTerm (ι u) (PowerSeries.map ι (P i j)))
    (ι (∑' n, jetEndpointTerm u (P i j) n)) from
    ((h i j).hasSum.map ι hi.continuous).congr_fun (fun n => (eq i j n).symm)).tsum_eq).symm
#print axioms transport_value_descend
end Q484.CrystalFull
