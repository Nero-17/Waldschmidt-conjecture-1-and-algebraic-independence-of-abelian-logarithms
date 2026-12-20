import Q484.HeightFull.VectorSigmaGenerators
import Q484.HeightFull.VectorPlaneLattice
namespace Q484.HeightFull
open Q484.Height
set_option maxHeartbeats 900000
noncomputable def vectorLatticeMap (a b : ℂ) : ℤ × ℤ →+ ℂ where
  toFun v := (v.1 : ℂ)*a + (v.2 : ℂ)*b
  map_zero' := by simp
  map_add' := by intro v w; simp; ring

theorem vectorSigmaBasis {S : ℂ → ℂ} (a b u v : ℂ)
    (hi : LinearIndependent ℝ ![a,b])
    (diff : Differentiable ℂ S) (one : deriv S 0 = 1)
    (zeros : ∀ z, S z = 0 ↔ z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice)
    (first : ∀ z, S (z+a) = -Complex.exp (u*(z+a/2)) * S z)
    (second : ∀ z, S (z+b) = -Complex.exp (v*(z+b/2)) * S z) :
    SigmaPeriods S (vectorLatticeMap a b) (vectorLatticeMap u v) ∧
    ∀ z, z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice ↔ ∃ w, vectorLatticeMap a b w = z := by
  have lat (z : ℂ) : z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice ↔ ∃ w, vectorLatticeMap a b w = z := by
    rw [PeriodPair.mem_lattice]
    constructor
    · rintro ⟨m,n,h⟩
      exact ⟨(m,n),h⟩
    · rintro ⟨⟨m,n⟩,h⟩
      exact ⟨m,n,h⟩
  refine ⟨vectorSigmaGenerators _ _ diff one (fun z => (zeros z).trans (lat z)) ?_ ?_,lat⟩
  · refine ⟨-Complex.exp (u*(a/2)),neg_ne_zero.mpr (Complex.exp_ne_zero _),?_⟩
    intro z
    simp [vectorLatticeMap,first,mul_add,Complex.exp_add]
    <;> ring <;> simp
  · refine ⟨-Complex.exp (v*(b/2)),neg_ne_zero.mpr (Complex.exp_ne_zero _),?_⟩
    intro z
    simp [vectorLatticeMap,second,mul_add,Complex.exp_add]
    <;> ring <;> simp
#print axioms vectorSigmaBasis
end Q484.HeightFull

