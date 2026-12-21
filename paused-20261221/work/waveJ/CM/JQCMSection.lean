import JQCMLimit
import JMCMSection
open Filter Finset
open scoped Topology
namespace Q484.JointCrystal

theorem cm_section_of_chart_series {I F G B : Type*}
    [NormedField F] [AddCommGroup G] [AddCommGroup B]
    (hu : ∀ x y : F, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (n : ℕ) (hn : 2 ≤ n) (label : localTorsion n B ≃ (ZMod n × ZMod n))
    (π : G →+ B) (chart : B → (I → Fˣ) → G)
    (proj : ∀ b, b ≠ 0 → ∀ t, π (chart b t) = b)
    (H : localTorsion n B → I → Fˣ)
    (graph : ∀ a b : localTorsion n B, a ≠ 0 → b ≠ 0 → a+b ≠ 0 →
      ∃ out : I → Fˣ,
        chart a.val (H a) + chart b.val (H b) = chart (a+b).val out ∧
        ∀ i, ∃ u v w z : ℕ → F, ∃ d e : F,
          Tendsto (fun k => ∑ j ∈ range k, u j) atTop (𝓝 (d * (H (a+b) i : F))) ∧
          Tendsto (fun k => ∑ j ∈ range k, v j) atTop (𝓝 e) ∧
          Tendsto (fun k => ∑ j ∈ range k, w j) atTop (𝓝 (e * (out i : F))) ∧
          Tendsto (fun k => ∑ j ∈ range k, z j) atTop (𝓝 d) ∧
          d ≠ 0 ∧ e ≠ 0 ∧ cm_triangle u v = cm_triangle w z) :
    ∃ s : localTorsion n B →+ G, (∀ b, π (s b) = b.val) ∧
      ∀ b, b ≠ 0 → s b = chart b.val (H b) := by
  apply cm_section_from_regular_charts n hn label π (fun b => chart b.val (H b))
  · intro b hb
    exact proj _ (fun e => hb (Subtype.ext e)) _
  · intro a b ha hb hab
    obtain ⟨out, hg, terms⟩ := graph a b ha hb hab
    have eq : H (a+b) = out := by
      funext i
      obtain ⟨u, v, w, z, d, e, h₁, h₂, h₃, h₄, hd, he, cross⟩ := terms i
      have h := cm_triangle_cross hu u v w z _ _ _ _ h₁ h₂ h₃ h₄ cross
      apply Units.ext
      apply mul_left_cancel₀ (mul_ne_zero hd he)
      calc
        d * e * (H (a+b) i : F) = d * (H (a+b) i : F) * e := by ring
        _ = e * (out i : F) * d := h
        _ = d * e * (out i : F) := by ring
    rw [hg, eq]

end Q484.JointCrystal
