import JUGeoChart

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart Filter
open scoped Topology

namespace Q484.Main

theorem corpet_all_cross_chart_inverse
    {I K L B : Type} [Finite I] [Field K] [NormedField L] [IsUltrametricDist L]
    {y w : B → (Spec (.of L) ⟶ space I K)} {x z : B → I → L}
    {l : Filter B} (hy : ∀ᶠ b in l, Normalized (y b) (x b))
    (hw : ∀ᶠ b in l, Normalized (w b) (z b))
    {c : ℝ} (hc : 0 < c)
    (hd : ∀ i j, Tendsto (fun b => x b i * z b j - x b j * z b i) l (𝓝 0)) :
    ∀ᶠ b in l, ∀ i, c ≤ ‖x b i‖ → inChart (w b) i ∧
      ∀ z' : I → L, Normalized (w b) z' →
        c ≤ ‖z' i‖ ∧ ‖(z' i)⁻¹‖ ≤ c⁻¹ := by
  apply Filter.eventually_all.mpr
  intro i
  let s := {b | c ≤ ‖x b i‖}
  have lower := corpet_moving_cross_chart_lower
    (l := l ⊓ Filter.principal s) (hy.filter_mono inf_le_left)
    (hw.filter_mono inf_le_left) (fun _ => i) hc
    (show ∀ᶠ b in l ⊓ Filter.principal s, c ≤ ‖x b i‖ from
      Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h))
    (fun j => (hd i j).mono_left inf_le_left)
  filter_upwards [Filter.eventually_inf_principal.mp lower] with b hb
  intro hi
  refine ⟨(hb hi).1, fun z' hz' => ?_⟩
  have h := (hb hi).2 z' hz'
  refine ⟨h, ?_⟩
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hc h

end Q484.Main
