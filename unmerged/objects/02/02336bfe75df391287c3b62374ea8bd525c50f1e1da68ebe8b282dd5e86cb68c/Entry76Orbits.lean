import Q484.Katz.Entry76Window
import Q484.JointCrystal.Entry75KatzTranspose
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal
variable {F K : Type} [Field F] [NormedField K] [CharZero F] [CharZero K]
    [Algebra F K] [IsUltrametricDist K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
namespace ModelData
variable [DecidableEq K] (G : ModelData F K)

def entry76Windows : Prop := ∀ x y, G.family.admissible x y →
    Entry76Window (G.lift (shortModel x y)) (G.frobenius (shortModel x y))

theorem entry76_orbits (h : G.entry76Windows) :
    ∀ x y, G.family.admissible x y →
      KatzOrbit F (G.frobenius (shortModel x y)) ∧
      (G.frobenius (shortModel x y)).trace = algebraMap F K (G.lift (shortModel x y)).trace ∧
      (G.frobenius (shortModel x y)).det = algebraMap F K (G.lift (shortModel x y)).det := by
  intro x y ha
  have ho : G.ordinary (shortModel x y) := ha.2.2.2.1
  obtain ⟨gen,tr,det⟩ := (h x y ha).rowOrbit ho.2.2.1 ho.2.2.2
  exact ⟨by simpa only [Matrix.transpose_transpose] using entry75KatzTranspose gen,tr,det⟩

#print axioms entry76_orbits
end ModelData
end Q484.Katz
