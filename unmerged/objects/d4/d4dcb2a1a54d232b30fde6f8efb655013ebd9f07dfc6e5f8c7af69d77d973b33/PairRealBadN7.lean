import Q484.JointCrystal.CurveBoxDual
import Q484.FourierCut.FamilyMap

namespace Q484.JointCrystal
open Q484.FourierCut
open scoped Classical
variable {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem pairRealBadN7 (M : Matrix (Fin d) (Fin d) (ZMod N)) (hM : IsUnit M)
    (keep : (Fin d → ZMod N) → Prop) (Ω : Set (Fin d → ℝ)) (η : ℝ)
    (bad : ℕ)
    (budget : (Finset.univ.filter (fun y : Fin d → ZMod N => ¬ keep y)).card +
      (Finset.univ.filter (fun z : Fin d → Fin N =>
        Metric.infDist (Q484.FourierCut.gridPoint z) Ωᶜ < 3 * η)).card ≤ bad) :
    let grid := fun y : G => torsionEquiv d N (curveBoxTransport M hM y.toAdd)
    ∃ badSet : Finset G, badSet.card ≤ bad ∧
      (∀ y ∉ badSet, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (grid y)) Ωᶜ) ∧
      ∀ y ∉ badSet, keep y.toAdd := by
  intro grid
  let e : G ≃ (Fin d → ZMod N) := Multiplicative.toAdd
  let t := (e.trans (curveBoxTransport M hM).toEquiv).trans (torsionEquiv d N)
  let invalid := Finset.univ.filter (fun y : Fin d → ZMod N => ¬ keep y)
  let cut := Finset.univ.filter (fun z : Fin d → Fin N =>
    Metric.infDist (Q484.FourierCut.gridPoint z) Ωᶜ < 3 * η)
  refine ⟨invalid.map e.symm.toEmbedding ∪ cut.map t.symm.toEmbedding, ?_, ?_, ?_⟩
  · apply (Finset.card_union_le _ _).trans
    rw [Finset.card_map, Finset.card_map]
    exact budget
  · intro y hy
    apply le_of_not_gt
    intro h
    apply hy
    apply Finset.mem_union_right
    exact Finset.mem_map.mpr ⟨t y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      t.symm_apply_apply y⟩
  · intro y hy
    by_contra h
    apply hy
    apply Finset.mem_union_left
    exact Finset.mem_map.mpr ⟨e y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      e.symm_apply_apply y⟩

#print axioms pairRealBadN7
end Q484.JointCrystal
