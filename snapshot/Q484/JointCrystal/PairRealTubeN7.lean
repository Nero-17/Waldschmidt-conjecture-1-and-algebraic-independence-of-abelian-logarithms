import Q484.JointCrystal.PairRealEdgeN7
import Q484.MixedSlots.ThreeGridSitesN6

namespace Q484.JointCrystal
open Q484.FourierCut Q484.Tubes Q484.ChartPhysical
open scoped Classical

theorem pairRealTubeN7 {ι : Type} [Fintype ι] {d p : ℕ} (hd : 0 < d)
    (z : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ) (v : Fin d → ℝ) (hv : ∀ i, z i (complexify v) ≠ 0)
    (h : Fin p → (Fin d → ℂ) → ℂ)
    (hs : ∀ a, ∃ (x : Fin d → ℂ) (b : ι → (Fin d → ℂ) → ℂ), h a = (fun y => ∏ j, b j y) ∧
      ∀ j, b j = (fun _ => 1) ∨ b j = (fun y => z j y - z j x)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) [NeZero N] (η : ℝ),
      1 ≤ (W : ℝ) → C ≤ W → 8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      let pole := fun j => {x | ‖h j (complexify x)‖ < η}
      (∀ j, (siteTube N η (pole j)).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N)) ∧
      ∀ (D R : ℕ) (δ : ℝ), 0 < δ → (δ + 3 * η) * N ≤ D → D * W ^ 40 ≤ N →
      (2 * d + p) * R ^ 40 ≤ W ^ 40 →
      (Finset.univ.filter (fun u : Fin d → Fin N =>
        Metric.infDist (Q484.FourierCut.gridPoint u) (siteDomain δ pole)ᶜ < 3 * η)).card *
          R ^ 40 ≤ Fintype.card (Fin d → ZMod N) := by
  obtain ⟨c,C,hc,hC,hh⟩ := finite_index_siteTube_count
    (fun j x => ‖h j (complexify x)‖) (fun j => threeGridTubeN6 hd z v hv (h j) (hs j))
  refine ⟨c,C,hc,hC,?_⟩
  intro N W inst η hw hcw he hm pole
  have ht := hh N W η (NeZero.pos N) hw hcw he hm
  refine ⟨ht, ?_⟩
  intro D R δ hδ hwidth hD hscale
  exact pairRealSiteEdgeN7 pole hd hδ hwidth hD hscale ht

#print axioms pairRealTubeN7
end Q484.JointCrystal
