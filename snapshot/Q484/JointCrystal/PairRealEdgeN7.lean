import Q484.JointCrystal.PairRealBadN7
import Q484.FourierCut.SiteGeometry

namespace Q484.JointCrystal
open Q484.FourierCut
open scoped Classical
variable {d N R : ℕ} [NeZero N] {η : ℝ}

theorem pairRealEdgeN7 (Ω : Set (Fin d → ℝ))
    (badGeom : Finset (Fin d → ZMod N))
    (hpoint : ∀ y ∉ badGeom, 3 * η ≤ Metric.infDist
      (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ) :
    (Finset.univ.filter (fun z : Fin d → Fin N =>
      Metric.infDist (Q484.FourierCut.gridPoint z) Ωᶜ < 3 * η)).card ≤ badGeom.card := by
  apply Finset.card_le_card_of_injOn (torsionEquiv d N).symm
  · intro z hz
    change (torsionEquiv d N).symm z ∈ badGeom
    by_contra h
    have hdist := hpoint _ h
    rw [Equiv.apply_symm_apply] at hdist
    exact (Finset.mem_filter.mp hz).2.not_ge hdist
  · exact (torsionEquiv d N).symm.injective.injOn

theorem pairRealSiteEdgeN7 {p D W : ℕ} {δ : ℝ}
    (pole : Fin p → Set (Fin d → ℝ)) (hd : 0 < d)
    (hδ : 0 < δ) (hwidth : (δ + 3 * η) * N ≤ D)
    (hw : D * W ^ 40 ≤ N) (hscale : (2 * d + p) * R ^ 40 ≤ W ^ 40)
    (ht : ∀ j, (siteTube N η (pole j)).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N)) :
    (Finset.univ.filter (fun z : Fin d → Fin N =>
      Metric.infDist (Q484.FourierCut.gridPoint z) (siteDomain δ pole)ᶜ < 3 * η)).card *
      R ^ 40 ≤ Fintype.card (Fin d → ZMod N) := by
  obtain ⟨hc, hp, _⟩ := site_geometry pole hd (NeZero.pos N) hδ hwidth hw hscale ht
  rw [Fintype.card_congr (torsionEquiv d N)]
  refine (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)).trans hc
  intro z hz
  by_contra h
  exact (Finset.mem_filter.mp hz).2.not_ge (hp z h)

#print axioms pairRealEdgeN7
#print axioms pairRealSiteEdgeN7
end Q484.JointCrystal
