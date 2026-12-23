import JMapBridgeN6JetThreeBoundaryFromSeries
import Q484.Arch.Series

namespace Q484.Arch

/-- N6Jet 在 N6OriginalTaylorJetOperator 识别原算子时调用 n6RadiusSeriesUnique。
以原 a₀ 和真实 Taylor jet 代入 a、b，用同一正半径的实际展开消去 ha、hb，
用两展开在单位环面表示同一函数消去 same，再对原截断指标集使用矩阵等式。 -/
theorem n6RadiusSeriesUnique {d : ℕ} {rad : ℝ} (hr : 0 < rad)
    {a b : (Fin d → ℕ) → ℂ} {f g : (Fin d → ℂ) → ℂ}
    (ha : N6JetRadiusSeries rad a f) (hb : N6JetRadiusSeries rad b g)
    (same : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → f z = g z) :
    a = b ∧ ∀ S : Finset (Fin d → ℕ), jetMulMatrix S a = jetMulMatrix S b := by
  let c := fun j : Fin d → ℕ => (a j - b j) * (rad : ℂ) ^ (∑ i, j i)
  have hc : Summable (fun j => ‖c j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (ha.1.add hb.1)
    intro j
    unfold c
    rw [sub_mul]
    exact norm_sub_le _ _
  have hs : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) →
      HasSum (fun j => c j * ∏ i, z i ^ j i) (f z - g z) := by
    intro z hz
    simpa only [c, sub_mul] using (ha.2 z hz).sub (hb.2 z hz)
  have eq : a = b := by
    funext j
    have bound : ‖c j‖ ≤ 0 :=
      polycircle_series_coeff_le c j (fun z => f z - g z) hc hs
        (fun z hz => by simp [same z hz])
    have zero : c j = 0 := norm_eq_zero.mp (le_antisymm bound (norm_nonneg _))
    have ne : (rad : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (pow_ne_zero _ ne))
  exact ⟨eq, fun S => congrArg (jetMulMatrix S) eq⟩

#print axioms n6RadiusSeriesUnique
end Q484.Arch
