import Q484.MixedSlots.ThreeShiftComplexSepN7
import Q484.MixedSlots.ThreeShiftPeriods

namespace Q484.MixedSlots
open Q484.Crystal Q484.JointCrystal Q484.FourierCut Matrix
open scoped PeriodPair
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K}
  (d : ∀ i, CurveBetti (E i) L)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])

def threeShiftComplexHitN7 (i : Fin 3) (δ : ℝ) (N : ℕ)
    (a y : (((E i).baseChange L).baseChange ℂ).toAffine.Point) : Prop :=
  ∃ u : ℂ, (d i).exp u = y - a ∧ ‖u‖ ≤ δ / (3 * N)

include hi in
theorem threeShiftComplexHit_sepN7 :
    ∃ δ : Fin 3 → ℝ, (∀ i, 0 < δ i) ∧
      ∀ (N : ℕ), 0 < N → ∀ i a y z,
        threeShiftComplexHitN7 d i (δ i) N a y →
        threeShiftComplexHitN7 d i (δ i) N a z →
        N • (y-z) = 0 → y = z := by
  have disc (i : Fin 3) : DiscreteTopology (d i).exp.ker := by
    have eq : (d i).exp.ker = (threeShiftPair d hi i).lattice.toAddSubgroup := by
      ext u
      change (d i).exp u = 0 ↔ u ∈ ((threeShiftPair d hi i).lattice : Set ℂ)
      rw [← threeShiftPeriods_range d hi i]
      exact (d i).exactness u
    rw [eq]
    change DiscreteTopology (threeShiftPair d hi i).lattice
    infer_instance
  choose δ hδ gap using fun i => @threeShiftComplexGapN7 (d i).exp.ker (disc i)
  exact ⟨δ,hδ,fun _ hn i a y z hy hz =>
    threeShiftComplexSepN7 (d i).exp (hδ i) (gap i) hn (a:=a) hy hz⟩

#print axioms threeShiftComplexHit_sepN7
end
end Q484.MixedSlots
