import JQGeoCrossChart

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart Filter
open scoped Topology

namespace Q484.Main

theorem corpet_eventually_cross_chart_lower
    {I K L B : Type} [Finite I] [Field K] [NormedField L] [IsUltrametricDist L]
    {y : Spec (.of L) ⟶ space I K} {x : I → L}
    (hy : Normalized y x)
    (w : B → (Spec (.of L) ⟶ space I K)) (z : B → I → L)
    (hw : ∀ b, Normalized (w b) (z b))
    {l : Filter B} (i : I) {c : ℝ} (hc : 0 < c) (hi : c ≤ ‖x i‖)
    (hd : ∀ j, Tendsto (fun b => x i * z b j - x j * z b i) l (𝓝 0)) :
    ∀ᶠ b in l, inChart (w b) i ∧
      ∀ z' : I → L, Normalized (w b) z' → c ≤ ‖z' i‖ := by
  have small : ∀ᶠ b in l, ∀ j, ‖x i * z b j - x j * z b i‖ < c := by
    apply Filter.eventually_all.mpr
    intro j
    exact (hd j).norm.eventually (gt_mem_nhds (by simpa using hc : ‖(0 : L)‖ < c))
  exact small.mono fun b hb => corpet_cross_chart_lower hy (hw b) i hc hi hb

theorem corpet_eventually_cross_chart_unit
    {I K L B : Type} [Finite I] [Field K] [NormedField L] [IsUltrametricDist L]
    {y : Spec (.of L) ⟶ space I K} {x : I → L}
    (hy : Normalized y x)
    (w : B → (Spec (.of L) ⟶ space I K)) (z : B → I → L)
    (hw : ∀ b, Normalized (w b) (z b))
    {l : Filter B} (i : I) (hi : ‖x i‖ = 1)
    (hd : ∀ j, Tendsto (fun b => x i * z b j - x j * z b i) l (𝓝 0)) :
    ∀ᶠ b in l, inChart (w b) i ∧
      ∀ z' : I → L, Normalized (w b) z' → ‖z' i‖ = 1 := by
  apply (corpet_eventually_cross_chart_lower hy w z hw i zero_lt_one hi.ge hd).mono
  intro b hb
  exact ⟨hb.1, fun z' hz' => le_antisymm (hz'.bound i) (hb.2 z' hz')⟩

end Q484.Main
