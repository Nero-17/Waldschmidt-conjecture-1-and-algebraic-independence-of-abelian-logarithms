import JPGeoNormalize
import JPGeoTranslate
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Main
theorem corpet_cross_chart_lower
    {I K L : Type} [Field K] [NormedField L] [IsUltrametricDist L]
    {y w : Spec (.of L) ⟶ space I K} {x z : I → L}
    (hy : Normalized y x) (hw : Normalized w z)
    (i : I) {c : ℝ} (hc : 0 < c) (hi : c ≤ ‖x i‖)
    (hd : ∀ j, ‖x i * z j - x j * z i‖ < c) :
    inChart w i ∧ ∀ z' : I → L, Normalized w z' → c ≤ ‖z' i‖ := by
  obtain ⟨j, hj⟩ := hw.unit
  obtain ⟨lower, ne⟩ :=
    JPGeoTranslate x z i j hc hi (by rw [hj, norm_one]) (hy.bound j) (hd j)
  refine ⟨(hw.mem i).mp ne, fun z' hz' => ?_⟩
  rw [← corpet_normalized_norm_eq hw hz' i]
  exact lower
end Q484.Main
