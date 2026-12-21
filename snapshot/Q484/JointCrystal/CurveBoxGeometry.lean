import Q484.HeightComplex.DyadicGeometry
import Q484.FourierCut.FamilyMap
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.Smooth Q484.Scales Q484.FourierCut Q484.Mixed Q484.Main
open scoped Classical
variable {d k m : ℕ} [NeZero (m^k)] {I : Type} [Fintype I]
    {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
theorem curveBoxGeometry {A : FrameForms J₀ d} {E : EllipticChart J₀}
    {periods : FW.Periods} {S : I → Finset ℂ} {ok : Multiplicative (Fin d → ZMod (m^k)) → Prop}
    {p v : ℕ} {r : ℝ} (h : DyadicGeometry (m := m) (k := k) A E periods S ok p v r)
    (hR : 1 ≤ smoothR m) (hmass : (m:ℝ)^p ≤ (2:ℝ)^⌈smoothR m ^2⌉₊) :
    ∃ (bad : Finset (Fin d → ZMod (m^k))) (Ω : Set (Fin d → ℝ)) (η : ℝ),
      bad.card * ⌊smoothR m⌋₊ ^40 ≤ Fintype.card (Fin d → ZMod (m^k)) ∧
      (∀ y ∉ bad, ok (.ofAdd y)) ∧
      (∀ y ∉ bad, 3*η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d (m^k) y)) Ωᶜ) ∧
      0 < η ∧ (smoothR m ^ ((v:ℝ)+1))⁻¹ ≤ η ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ω, ∀ j, δ ≤ y j ∧ y j ≤ 1-δ) ∧
      generatorBalls (A.chart E) Ω η (smoothR m ^ ((v:ℝ)+1))⁻¹ ((2:ℝ)^⌈smoothR m ^2⌉₊) := by
  obtain ⟨X,bad,Ω,η,ρ,δ,W,_,balls,_,hcard,hgood,hdist,hu,hW,hWp,hδ,hη,hρ,hη₀,hρ₀,_⟩ := h.unpack
  have hr : (smoothR m ^ ((v:ℝ)+1))⁻¹ ≤ ((smoothR m)^v)⁻¹ := by
    rw [Real.rpow_add_one (smoothR_pos m).ne', Real.rpow_natCast]
    exact inv_anti₀ (pow_pos (smoothR_pos m) _) (le_mul_of_one_le_right (pow_pos (smoothR_pos m) _).le hR)
  let e : Multiplicative (Fin d → ZMod (m^k)) ≃ (Fin d → ZMod (m^k)) := Multiplicative.toAdd
  have hn (y) (hy : y ∉ bad.map e.toEmbedding) : Multiplicative.ofAdd y ∉ bad :=
    fun hmem => hy (Finset.mem_map.mpr ⟨_,hmem,rfl⟩)
  refine ⟨bad.map e.toEmbedding,Ω,η,?_,fun y hy => hgood _ (hn y hy),
    fun y hy => hdist _ (hn y hy),hη₀,hr.trans hη,⟨δ,hδ,hu⟩,?_⟩
  · rw [Finset.card_map, ← Fintype.card_congr e]
    exact hcard
  · intro x hx
    obtain ⟨ana,bnd⟩ := balls x hx
    exact ⟨fun j z hz => ana j z (Metric.closedBall_subset_closedBall (hr.trans hρ) hz),
      fun z hz j => (bnd z (Metric.closedBall_subset_closedBall (hr.trans hρ) hz) j).trans
        (hWp.trans hmass)⟩
#print axioms curveBoxGeometry
end Q484.JointCrystal
