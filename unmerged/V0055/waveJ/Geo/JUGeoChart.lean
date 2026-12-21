import JQGeoCrossChart

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart Filter
open scoped Topology

namespace Q484.Main

theorem corpet_moving_cross_chart_lower
    {I K L B : Type} [Finite I] [Field K] [NormedField L] [IsUltrametricDist L]
    {y w : B → (Spec (.of L) ⟶ space I K)} {x z : B → I → L}
    {l : Filter B} (hy : ∀ᶠ b in l, Normalized (y b) (x b))
    (hw : ∀ᶠ b in l, Normalized (w b) (z b))
    (i : B → I) {c : ℝ} (hc : 0 < c) (hi : ∀ᶠ b in l, c ≤ ‖x b (i b)‖)
    (hd : ∀ j, Tendsto (fun b => x b (i b) * z b j - x b j * z b (i b)) l (𝓝 0)) :
    ∀ᶠ b in l, inChart (w b) (i b) ∧
      ∀ z' : I → L, Normalized (w b) z' → c ≤ ‖z' (i b)‖ := by
  have small : ∀ᶠ b in l, ∀ j, ‖x b (i b) * z b j - x b j * z b (i b)‖ < c := by
    apply Filter.eventually_all.mpr
    intro j
    exact (hd j).norm.eventually (gt_mem_nhds (by simpa using hc : ‖(0 : L)‖ < c))
  filter_upwards [hy, hw, hi, small] with b h₁ h₂ h₃ h₄
  exact corpet_cross_chart_lower h₁ h₂ (i b) hc h₃ h₄

end Q484.Main
