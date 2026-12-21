import Q484.HeightFull.VectorSigmaBasis
import Q484.HeightComplex.PrincipalFW
namespace Q484.HeightFull
open Q484.Height
variable (a b : ℂ) (hi : LinearIndependent ℝ ![a,b])

noncomputable def vectorArchPeriods : FW.Periods where
  a := a
  b := b
  independent := by
    intro x y h
    have hs : ∑ i : Fin 2, ![x,y] i • ![a,b] i = 0 := by
      simpa [Fin.sum_univ_two,Complex.real_smul] using h
    have hz := Fintype.linearIndependent_iff.mp hi ![x,y] hs
    exact ⟨hz 0,hz 1⟩

theorem vectorArchPeriods_eq (k : ℤ × ℤ) :
    vectorLatticeMap a b k = FW.period (vectorArchPeriods a b hi) k := rfl

include hi in
theorem vectorLatticeMap_injective : Function.Injective (vectorLatticeMap a b) := by
  intro x y h
  have he := (vectorArchPeriods a b hi).independent ((x.1-y.1 : ℤ) : ℝ)
    ((x.2-y.2 : ℤ) : ℝ) (by
      change (x.1 : ℂ)*a + (x.2 : ℂ)*b = (y.1 : ℂ)*a + (y.2 : ℂ)*b at h
      change _ * a + _ * b = 0
      push_cast
      linear_combination h)
  apply Prod.ext
  · exact sub_eq_zero.mp (by exact_mod_cast he.1)
  · exact sub_eq_zero.mp (by exact_mod_cast he.2)

#print axioms vectorArchPeriods
#print axioms vectorArchPeriods_eq
#print axioms vectorLatticeMap_injective
end Q484.HeightFull
