import Q484.Main.RationalRanks
namespace Q484.Rank

theorem actual39_certified_span {r n m s : ℕ}
    (E : Matrix (Fin r) (Fin n × Fin m) ℚ)
    (P : Matrix (Fin n × Fin m) (Fin s) ℚ)
    (L : Matrix (Fin s) (Fin n × Fin m) ℚ)
    (T : Matrix (Fin n × Fin m) (Fin r) ℚ)
    (hEP : E * P = 0) (hPL : P * L + T * E = 1) :
    Submodule.span ℚ (Set.range (fun j z => P z j)) =
      LinearMap.ker E.mulVecLin := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply LinearMap.mem_ker.mpr
    change E.mulVec (fun z => P z j) = 0
    funext i
    change (E * P) i j = 0
    rw [hEP]
    rfl
  · intro x hx
    have hx0 : E.mulVec x = 0 := LinearMap.mem_ker.mp hx
    have h := congrArg (fun A : Matrix (Fin n × Fin m) (Fin n × Fin m) ℚ =>
      A.mulVec x) hPL
    change (P * L + T * E).mulVec x = (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℚ).mulVec x at h
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx0,
      Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] at h
    have hrepr : (∑ j : Fin s, L.mulVec x j • (fun z => P z j)) = x := by
      refine Eq.trans ?_ h
      funext z
      rw [Finset.sum_apply]
      change (∑ j : Fin s, L.mulVec x j * P z j) = ∑ j : Fin s, P z j * L.mulVec x j
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [← hrepr]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem actual39_rational_kernel {K I : Type} [Field K] [CharZero K] [Fintype I]
    {r : ℕ} (V : Submodule K (I → K)) (E : Matrix (Fin r) I ℚ)
    (hle : V ≤ LinearMap.ker (E.map (algebraMap ℚ K)).mulVecLin)
    (hdim : Module.finrank K (LinearMap.ker (E.map (algebraMap ℚ K)).mulVecLin) ≤
      Module.finrank K V) :
    rationalPart V = LinearMap.ker E.mulVecLin := by
  classical
  have he : V = LinearMap.ker (E.map (algebraMap ℚ K)).mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hle hdim
  ext y
  change (fun z => algebraMap ℚ K (y z)) ∈ V ↔ _
  rw [he, LinearMap.mem_ker, LinearMap.mem_ker]
  change (E.map (algebraMap ℚ K)).mulVec (fun z => algebraMap ℚ K (y z)) = 0 ↔ E.mulVec y = 0
  constructor
  · intro h
    funext i
    apply (algebraMap ℚ K).injective
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, map_zero,
      map_sum, map_mul] using congrFun h i
  · intro h
    funext i
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, map_zero,
      map_sum, map_mul] using congrArg (algebraMap ℚ K) (congrFun h i)
end Q484.Rank
