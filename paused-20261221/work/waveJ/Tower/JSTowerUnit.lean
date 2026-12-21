import JQTowerActual
namespace Q484.HeightGrid
theorem towerScaledMixedUnit {K : Type} [NormedField K]
    [IsUltrametricDist K] (n g c q d t : K)
    (hg : ‖n * g‖ ≤ 1)
    (hcq : ‖n * (c * q)‖ ≤ 1)
    (hdt : ‖n * (d * t)‖ ≤ 1) :
    ‖n * (g + c * q - d * t)‖ ≤ 1 := by
  rw [mul_sub, mul_add, sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  refine max_le ?_ ?_
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hg hcq)
  · rw [norm_neg]
    exact hdt
end Q484.HeightGrid
