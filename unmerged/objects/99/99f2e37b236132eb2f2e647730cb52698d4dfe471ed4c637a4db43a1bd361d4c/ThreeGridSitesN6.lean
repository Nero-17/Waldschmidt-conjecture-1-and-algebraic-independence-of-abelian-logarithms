import Q484.MixedSlots.ThreeGridTubeN6
import Q484.FourierCut.OptionSites
namespace Q484.ChartPhysical
open Q484.FourierCut Q484.Tubes Q484.Arch

theorem threeGridSitesN6 {ι J : Type} [Fintype ι] [Fintype J] {d : ℕ} (hd : 0 < d)
    (z : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ) (v : Fin d → ℝ) (hv : ∀ i, z i (complexify v) ≠ 0)
    (h : J → (Fin d → ℂ) → ℂ)
    (hs : ∀ a, ∃ (x : Fin d → ℂ) (b : ι → (Fin d → ℂ) → ℂ), h a = (fun y => ∏ j, b j y) ∧
      ∀ j, b j = (fun _ => 1) ∨ b j = (fun y => z j y - z j x)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (η : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      ∀ (D R : ℕ) (δ : ℝ), 0 < δ → (δ + 3 * η) * N ≤ D → D * W ^ 40 ≤ N →
      (2 * d + Fintype.card J) * R ^ 40 ≤ W ^ 40 →
      ∃ (bad : Finset (Fin d → Fin N)) (S : Set (Fin d → ℝ)),
        bad.card * R ^ 40 ≤ Fintype.card (Fin d → Fin N) ∧
        (∀ x ∉ bad, 3 * η ≤ Metric.infDist (gridPoint x) Sᶜ) ∧
        (∀ y ∈ S, ∀ i, δ ≤ y i ∧ y i ≤ 1 - δ) ∧
        ∀ y ∈ S, ∀ a, η ≤ ‖h a (complexify y)‖ := by
  classical
  let e := Fintype.equivFin J
  obtain ⟨c,C,hc,hC,hh⟩ := finite_index_siteTube_count
    (fun j x => ‖h j (complexify x)‖) (fun j => threeGridTubeN6 hd z v hv (h j) (hs j))
  refine ⟨c,C,hc,hC,?_⟩
  intro N W η hn hw hcw he hm D R δ hδ hwidth hD hscale
  let pole := fun i => {x | ‖h (e.symm i) (complexify x)‖ < η}
  obtain ⟨hcard,hdist,hedge⟩ := site_geometry pole hd hn hδ hwidth hD hscale
    (fun i => hh N W η hn hw hcw he hm (e.symm i))
  refine ⟨siteBad N D η pole,siteDomain δ pole,hcard,hdist,hedge,?_⟩
  intro y hy a
  simpa [pole] using hy.2 (e a)
#print axioms threeGridSitesN6
end Q484.ChartPhysical
